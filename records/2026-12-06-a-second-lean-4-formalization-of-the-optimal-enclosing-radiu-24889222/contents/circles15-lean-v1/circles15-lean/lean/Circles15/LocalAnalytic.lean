import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Circles15.Reduction

/-!
# Lemma 5: Analytic Odd-5-Cycle Local Optimality on `[rho5 - 1/32, rho5 + 1/32]^5`

We prove that NO strict 15-circle packing can have composition `(2, 2, 2, 2, 2)` with all 5 inner
radii inside `[rho5 - 1/32, rho5 + 1/32]` (and hence inside `[109449/65536, 113544/65536]`).

Proof summary:
1. Exact values & derivatives at `rho5`:
   - `Theta rho5 rho5 = 2 * π / 5`
   - `th0 + 2 * psi rho5 = 2 * π / 5`
   - `psi'(rho5) = h5 / rho5 = c2`, `∂_a Theta(rho5, rho5) = -1 / (rho5 * h5) = -c1`
2. Exact 2nd-derivative bounds on `[167/100, 174/100] ⊃ [rho5 - 1/32, rho5 + 1/32]` (zero grid!):
   - `psi''(a) ≥ -9/2` by strict monotonicity of `-psi''(a)` (attained at `a = 167/100`, `≤ 4.33 < 4.5`).
   - `d²/dt² Theta(rho5 + t*da, rho5 + t*db) ≥ -(9/2) * (da^2 + db^2)` by 1-box Gershgorin
     (`haa ≥ -1/5`, `|hab| ≤ 7/8`, `-1/5 - 7/8 = -43/40 ≥ -9/2`).
3. 1D Taylor lower bounds (`taylor_lower_unit`):
   - `psi (rho5 + d) ≥ psi rho5 + c2 * d - (9/4) * d^2`
   - `Theta (rho5 + da) (rho5 + db) ≥ 2*π/5 - c1 * (da + db) - (9/4) * (da^2 + db^2)`
4. Odd-5-cycle identity `2 * |δ_j| ≤ ∑_k |δ_k + δ_{k+1}|` + `(2/5) * c1 > 9/64` gives
   `2 * π < 2 * π`, contradiction!
-/

namespace Circles15

open EuclideanGeometry

/-! ### Elementary 1D quadratic Taylor lower bound from `φ'' ≥ -M` -/

lemma taylor_lower_unit {φ φ' φ'' : ℝ → ℝ} {M : ℝ}
    (h1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t)
    (h2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' t) t)
    (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, -M ≤ φ'' t) :
    φ 0 + φ' 0 - M / 2 ≤ φ 1 := by
  -- Step 1: g(t) = φ'(t) - φ'(0) + M * t is monotone increasing on [0, 1], so g(t) ≥ 0.
  let g : ℝ → ℝ := fun t => φ' t - φ' 0 + M * t
  have hg_has : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (φ'' t + M) t := fun t ht => by
    have hA := (h2 t ht).sub_const (φ' 0)
    have hB : HasDerivAt (fun x : ℝ => M * x) M t := by
      simpa using (hasDerivAt_id t).const_mul M
    exact hA.add hB
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := fun t ht =>
    (hg_has t ht).continuousAt.continuousWithinAt
  have hg_diff : DifferentiableOn ℝ g (interior (Set.Icc 0 1)) := fun t ht =>
    (hg_has t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hg_deriv : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1), 0 ≤ deriv g t := fun t ht => by
    rw [(hg_has t (interior_subset ht)).deriv]
    linarith [hM t (interior_subset ht)]
  have hg_mono : MonotoneOn g (Set.Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hg_cont hg_diff hg_deriv
  have hg_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g t := fun t ht => by
    have h0 : g 0 = 0 := by simp [g]
    have hle := hg_mono ⟨le_rfl, by norm_num⟩ ht ht.1
    linarith
  -- Step 2: f(t) = φ(t) - φ(0) - φ'(0) * t + (M / 2) * t^2 has derivative g(t) ≥ 0 on [0, 1].
  let f : ℝ → ℝ := fun t => φ t - φ 0 - φ' 0 * t + (M / 2) * t ^ 2
  have hf_has : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (g t) t := fun t ht => by
    have hA := ((h1 t ht).sub_const (φ 0)).sub (by simpa using (hasDerivAt_id t).const_mul (φ' 0))
    have hB : HasDerivAt (fun x : ℝ => (M / 2) * x ^ 2) ((M / 2) * (2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_mul (M / 2)
    have hC := hA.add hB
    exact hC.congr_deriv (by dsimp [g]; ring)
  have hf_cont : ContinuousOn f (Set.Icc 0 1) := fun t ht =>
    (hf_has t ht).continuousAt.continuousWithinAt
  have hf_diff : DifferentiableOn ℝ f (interior (Set.Icc 0 1)) := fun t ht =>
    (hf_has t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hf_deriv : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1), 0 ≤ deriv f t := fun t ht => by
    rw [(hf_has t (interior_subset ht)).deriv]
    exact hg_nn t (interior_subset ht)
  have hf_mono : MonotoneOn f (Set.Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hf_cont hf_diff hf_deriv
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 := hf_mono ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
  dsimp [f] at hf0 hf1
  linarith

/-! ### Exact values at `rho5` -/

lemma cos_two_pi_div_five : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
  have h2 : 2 * Real.pi / 5 = 2 * (Real.pi / 5) := by ring
  rw [h2, Real.cos_two_mul, Real.cos_pi_div_five]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

lemma cosTheta_rho5_rho5 : cosTheta rho5 rho5 = Real.cos (2 * Real.pi / 5) := by
  rw [cos_two_pi_div_five]
  unfold cosTheta
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hr : rho5 ^ 2 = 2 + 2 / Real.sqrt 5 := rho5_sq
  have hne : rho5 ≠ 0 := rho5_pos.ne'
  have hne5 : Real.sqrt 5 ≠ 0 := sqrt5_pos.ne'
  have hnum : (rho5 ^ 2 + rho5 ^ 2 - 4) * 4 * Real.sqrt 5 =
      (Real.sqrt 5 - 1) * (2 * rho5 * rho5) * Real.sqrt 5 := by
    have hr5 : rho5 ^ 2 * Real.sqrt 5 = 2 * Real.sqrt 5 + 2 := by
      rw [hr]; field_simp [hne5]
    have hmul : (Real.sqrt 5 - 1) * (2 * rho5 * rho5) * Real.sqrt 5 =
        2 * (Real.sqrt 5 - 1) * (rho5 ^ 2 * Real.sqrt 5) := by ring
    have hlhs : (rho5 ^ 2 + rho5 ^ 2 - 4) * 4 * Real.sqrt 5 =
        8 * (rho5 ^ 2 * Real.sqrt 5) - 16 * Real.sqrt 5 := by ring
    rw [hmul, hlhs, hr5]
    nlinarith [h5]
  have hnum2 : (rho5 ^ 2 + rho5 ^ 2 - 4) * 4 = (Real.sqrt 5 - 1) * (2 * rho5 * rho5) :=
    mul_right_cancel₀ hne5 hnum
  rw [div_eq_div_iff (by positivity) (by norm_num)]
  exact hnum2

lemma Theta_rho5_rho5 : Theta rho5 rho5 = 2 * Real.pi / 5 := by
  unfold Theta
  rw [cosTheta_rho5_rho5, min_eq_right (Real.cos_le_one _), max_eq_right (Real.neg_one_le_cos _)]
  exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])

lemma cosPsi_rho5 : cosPsi rho5 = (h5 + 1) ^ 2 / (rho5 * r15) := by
  unfold cosPsi
  have hnum : rho5 ^ 2 + r15 ^ 2 - 4 = 2 * (h5 + 1) ^ 2 := by
    rw [rho5_sq_eq_h5, r15_sq_eq_h5]; ring
  rw [hnum]
  have hne1 : rho5 ≠ 0 := rho5_pos.ne'
  have hne2 : r15 ≠ 0 := r15_pos.ne'
  field_simp [hne1, hne2]

lemma sin_psi_rho5 : Real.sin (psi rho5) = 2 / (rho5 * r15) := by
  have hh5p : 0 < h5 + 1 := by linarith [h5_pos]
  have hcos_gt0 : 0 < cosPsi rho5 := by
    rw [cosPsi_rho5]; exact div_pos (sq_pos_of_pos hh5p) (mul_pos rho5_pos r15_pos)
  have hcos_lt1 : cosPsi rho5 < 1 := by
    rw [cosPsi_rho5, div_lt_one (mul_pos rho5_pos r15_pos)]
    have hid : (rho5 * r15) ^ 2 - (h5 + 1) ^ 4 = 4 := by
      have : (rho5 * r15) ^ 2 = rho5 ^ 2 * r15 ^ 2 := by ring
      rw [this, rho5_sq_eq_h5, r15_sq_eq_h5]; ring
    have hlt : (h5 + 1) ^ 4 < (rho5 * r15) ^ 2 := by linarith
    have hnn1 : 0 ≤ (h5 + 1) ^ 2 := sq_nonneg _
    have hnn2 : 0 ≤ rho5 * r15 := (mul_pos rho5_pos r15_pos).le
    nlinarith
  have hpsi_eq : psi rho5 = Real.arccos (cosPsi rho5) := by
    unfold psi
    rw [min_eq_right hcos_lt1.le, max_eq_right (by linarith)]
  rw [hpsi_eq, Real.sin_arccos, cosPsi_rho5]
  have hid : 1 - ((h5 + 1) ^ 2 / (rho5 * r15)) ^ 2 = (2 / (rho5 * r15)) ^ 2 := by
    have h4 : (rho5 * r15) ^ 2 - (h5 + 1) ^ 4 = 4 := by
      have : (rho5 * r15) ^ 2 = rho5 ^ 2 * r15 ^ 2 := by ring
      rw [this, rho5_sq_eq_h5, r15_sq_eq_h5]; ring
    rw [div_pow, div_pow]
    field_simp [rho5_pos.ne', r15_pos.ne']
    nlinarith
  rw [hid, Real.sqrt_sq (div_nonneg (by norm_num) (mul_pos rho5_pos r15_pos).le)]

lemma cos_psi_rho5 : Real.cos (psi rho5) = (h5 + 1) ^ 2 / (rho5 * r15) := by
  have hh5p : 0 < h5 + 1 := by linarith [h5_pos]
  have hcos_gt0 : 0 < cosPsi rho5 := by
    rw [cosPsi_rho5]; exact div_pos (sq_pos_of_pos hh5p) (mul_pos rho5_pos r15_pos)
  have hcos_lt1 : cosPsi rho5 < 1 := by
    rw [cosPsi_rho5, div_lt_one (mul_pos rho5_pos r15_pos)]
    have hid : (rho5 * r15) ^ 2 - (h5 + 1) ^ 4 = 4 := by
      have : (rho5 * r15) ^ 2 = rho5 ^ 2 * r15 ^ 2 := by ring
      rw [this, rho5_sq_eq_h5, r15_sq_eq_h5]; ring
    nlinarith [mul_pos rho5_pos r15_pos]
  unfold psi
  rw [min_eq_right hcos_lt1.le, max_eq_right (by linarith),
      Real.cos_arccos (by linarith) hcos_lt1.le, cosPsi_rho5]

lemma th0_add_two_psi_rho5 : th0 + 2 * psi rho5 = 2 * Real.pi / 5 := by
  -- Compute cos(th0 / 2) = (h5 + 2) / r15 and sin(th0 / 2) = 1 / r15:
  have hth0_mem : 0 ≤ th0 ∧ th0 ≤ Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hcos_th0 : Real.cos th0 = 1 - 2 / r15 ^ 2 := by
    unfold th0
    have hge : -1 ≤ 1 - 2 / r15 ^ 2 := by
      have : 2 / r15 ^ 2 < 1 := (div_lt_one (sq_pos_of_pos r15_pos)).mpr (by nlinarith [r15_gt])
      linarith
    have hle : 1 - 2 / r15 ^ 2 ≤ 1 := by
      have : 0 ≤ 2 / r15 ^ 2 := div_nonneg (by norm_num) (sq_nonneg r15)
      linarith
    exact Real.cos_arccos hge hle
  have hsin_half_nn : 0 ≤ Real.sin (th0 / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hcos_half_nn : 0 ≤ Real.cos (th0 / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have hsin_half : Real.sin (th0 / 2) = 1 / r15 := by
    have hsq : Real.sin (th0 / 2) ^ 2 = (1 / r15) ^ 2 := by
      have h2 := Real.cos_two_mul' (th0 / 2)
      have hss := Real.sin_sq_add_cos_sq (th0 / 2)
      have hmul : 2 * (th0 / 2) = th0 := by ring
      rw [hmul, hcos_th0] at h2
      have hdiv : (1 / r15) ^ 2 = 1 / r15 ^ 2 := by ring
      have hdiv2 : 2 / r15 ^ 2 = 2 * (1 / r15 ^ 2) := by ring
      linarith
    have hinv_nn : 0 ≤ 1 / r15 := div_nonneg one_pos.le r15_pos.le
    nlinarith
  have hcos_half : Real.cos (th0 / 2) = (h5 + 2) / r15 := by
    have hsq : Real.cos (th0 / 2) ^ 2 = ((h5 + 2) / r15) ^ 2 := by
      have hss := Real.sin_sq_add_cos_sq (th0 / 2)
      rw [hsin_half] at hss
      have hne : r15 ≠ 0 := r15_pos.ne'
      have hr : r15 ^ 2 = (h5 + 2) ^ 2 + 1 := r15_sq_eq_h5
      have hident : 1 - (1 / r15) ^ 2 = ((h5 + 2) / r15) ^ 2 := by
        field_simp [hne]; linarith
      linarith
    have hpos : 0 ≤ (h5 + 2) / r15 := div_nonneg (by linarith [h5_pos]) r15_pos.le
    nlinarith
  -- Now cos(psi rho5 + th0 / 2) = h5 / rho5 = cos(π / 5)!
  have hcos_sum : Real.cos (psi rho5 + th0 / 2) = h5 / rho5 := by
    rw [Real.cos_add, cos_psi_rho5, sin_psi_rho5, hcos_half, hsin_half]
    have hne1 : rho5 ≠ 0 := rho5_pos.ne'
    have hne2 : r15 ≠ 0 := r15_pos.ne'
    have hr : r15 ^ 2 = (h5 + 2) ^ 2 + 1 := r15_sq_eq_h5
    field_simp [hne1, hne2]
    linear_combination -h5 * hr
  have hcos_eq : h5 / rho5 = Real.cos (Real.pi / 5) := by
    rw [Real.cos_pi_div_five]
    have h5s : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hsq : (h5 / rho5) ^ 2 = ((1 + Real.sqrt 5) / 4) ^ 2 := by
      rw [div_pow, h5_sq, rho5_sq]
      have hne5 : Real.sqrt 5 ≠ 0 := sqrt5_pos.ne'
      have hden_pos : 0 < 2 + 2 / Real.sqrt 5 := by positivity
      rw [div_eq_iff hden_pos.ne']
      have hmul5 : (1 + 2 / Real.sqrt 5) * Real.sqrt 5 =
          ((1 + Real.sqrt 5) / 4) ^ 2 * (2 + 2 / Real.sqrt 5) * Real.sqrt 5 := by
        field_simp [hne5]
        nlinarith [h5s]
      exact mul_right_cancel₀ hne5 hmul5
    have hpos1 : 0 ≤ h5 / rho5 := div_nonneg h5_pos.le rho5_pos.le
    have hpos2 : 0 ≤ (1 + Real.sqrt 5) / 4 := by positivity
    nlinarith
  have hpsi_le_half : psi rho5 ≤ Real.pi / 2 := by
    have hcos_nn : 0 ≤ Real.cos (psi rho5) := by
      rw [cos_psi_rho5]; exact div_nonneg (by positivity) (mul_pos rho5_pos r15_pos).le
    have hmem : psi rho5 ∈ Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    by_contra hgt
    push Not at hgt
    have hneg : Real.cos (psi rho5) < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by
      have hlt : psi rho5 < Real.pi := by
        by_contra hge
        have heq : psi rho5 = Real.pi := le_antisymm hmem.2 (not_lt.mp hge)
        rw [heq, Real.cos_pi] at hcos_nn; linarith
      linarith [Real.pi_pos])
    linarith
  have hpsi_nn : 0 ≤ psi rho5 := Real.arccos_nonneg _
  have hsum_mem : 0 ≤ psi rho5 + th0 / 2 ∧ psi rho5 + th0 / 2 ≤ Real.pi :=
    ⟨by linarith, by linarith⟩
  have heq_half : psi rho5 + th0 / 2 = Real.pi / 5 := by
    have h1 : Real.arccos (Real.cos (psi rho5 + th0 / 2)) = Real.arccos (Real.cos (Real.pi / 5)) := by
      rw [hcos_sum, hcos_eq]
    rw [Real.arccos_cos hsum_mem.1 hsum_mem.2,
        Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])] at h1
    exact h1
  linarith

/-! ### Part 1: `psi` quadratic Taylor lower bound on `[rho5 - 1/32, rho5 + 1/32]` -/

private lemma box_subset_167_174 {d : ℝ} (hd : |d| ≤ 1 / 32) :
    (167 : ℝ) / 100 ≤ rho5 + d ∧ rho5 + d ≤ (174 : ℝ) / 100 := by
  have habs := abs_le.mp hd
  exact ⟨by linarith [rho5_gt], by linarith [rho5_lt]⟩

private lemma cosPsi_bounds_on_box {a : ℝ} (ha1 : (167 : ℝ) / 100 ≤ a) (ha2 : a ≤ (174 : ℝ) / 100) :
    0 < cosPsi a ∧ cosPsi a ≤ (9514 : ℝ) / 10000 := by
  have ha0 : 0 < a := by linarith
  have hden : 0 < 2 * a * r15 := mul_pos (mul_pos (by norm_num) ha0) r15_pos
  constructor
  · unfold cosPsi
    apply div_pos _ hden
    nlinarith [r15_gt]
  · -- cosPsi a ≤ cosPsi (167/100) ≤ 9514/10000
    have hmono : cosPsi a ≤ cosPsi ((167 : ℝ) / 100) := by
      unfold cosPsi
      have hdiff : ((167 / 100 : ℝ) ^ 2 + r15 ^ 2 - 4) / (2 * (167 / 100) * r15) -
          (a ^ 2 + r15 ^ 2 - 4) / (2 * a * r15) =
          (a - 167 / 100) * (r15 ^ 2 - 4 - (167 / 100) * a) / (2 * r15 * (167 / 100) * a) := by
        field_simp [ha0.ne', r15_pos.ne']; ring
      have hfac : 0 ≤ r15 ^ 2 - 4 - (167 / 100) * a := by nlinarith [r15_gt]
      have hnn : 0 ≤ (a - 167 / 100) * (r15 ^ 2 - 4 - (167 / 100) * a) / (2 * r15 * (167 / 100) * a) :=
        div_nonneg (mul_nonneg (by linarith) hfac) (by
          have : 0 < 2 * r15 := by linarith [r15_pos]
          positivity)
      linarith
    have hpt : cosPsi ((167 : ℝ) / 100) ≤ (9514 : ℝ) / 10000 := by
      unfold cosPsi
      rw [div_le_iff₀ (mul_pos (by norm_num) r15_pos)]
      nlinarith [r15_gt, r15_lt]
    linarith

lemma psi_taylor_lower {d : ℝ} (hd : |d| ≤ 1 / 32) :
    psi rho5 + (h5 / rho5) * d - (9 / 4 : ℝ) * d ^ 2 ≤ psi (rho5 + d) := by
  let a : ℝ → ℝ := fun t => rho5 + t * d
  let g : ℝ → ℝ := fun x => cosPsi x
  let gp : ℝ → ℝ := fun x => (x ^ 2 - (r15 ^ 2 - 4)) / (2 * x ^ 2 * r15)
  let gpp : ℝ → ℝ := fun x => (r15 ^ 2 - 4) / (x ^ 3 * r15)
  have ha_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, (167 : ℝ) / 100 ≤ a t ∧ a t ≤ (174 : ℝ) / 100 := by
    intro t ht
    have htd : |t * d| ≤ 1 / 32 := by
      rw [abs_mul, abs_of_nonneg ht.1]
      nlinarith [abs_nonneg d, ht.2]
    exact box_subset_167_174 htd
  have ha_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < a t := fun t ht => by linarith [(ha_mem t ht).1]
  have hg_bnd : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < g (a t) ∧ g (a t) ≤ 9514 / 10000 := fun t ht =>
    cosPsi_bounds_on_box (ha_mem t ht).1 (ha_mem t ht).2
  have h1mg2_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < 1 - g (a t) ^ 2 := fun t ht => by
    have hb := hg_bnd t ht; nlinarith
  let φ : ℝ → ℝ := fun t => Real.arccos (g (a t))
  let φ' : ℝ → ℝ := fun t => -(gp (a t) * d) / Real.sqrt (1 - g (a t) ^ 2)
  let φ'' : ℝ → ℝ := fun t =>
    -d ^ 2 * (gpp (a t) * (1 - g (a t) ^ 2) + g (a t) * gp (a t) ^ 2) /
      ((1 - g (a t) ^ 2) * Real.sqrt (1 - g (a t) ^ 2))
  have has_a : ∀ t, HasDerivAt a d t := fun t => by
    have h := ((hasDerivAt_id t).mul_const d).const_add rho5
    simpa [a] using h
  have has_g : ∀ x, x ≠ 0 → HasDerivAt g (gp x) x := fun x hx => by
    have hnum : HasDerivAt (fun y : ℝ => y ^ 2 + r15 ^ 2 - 4) (2 * x) x := by
      have h := (((hasDerivAt_pow 2 x).add_const (r15 ^ 2)).sub_const 4)
      exact h.congr_deriv (by ring)
    have hden : HasDerivAt (fun y : ℝ => 2 * y * r15) (2 * r15) x := by
      have h := ((hasDerivAt_id x).const_mul 2).mul_const r15
      exact h.congr_deriv (by ring)
    have hq := hnum.div hden (mul_ne_zero (mul_ne_zero two_ne_zero hx) r15_pos.ne')
    exact hq.congr_deriv (by unfold gp; field_simp [hx, r15_pos.ne']; ring)
  have has_gp : ∀ x, x ≠ 0 → HasDerivAt gp (gpp x) x := fun x hx => by
    have hnum : HasDerivAt (fun y : ℝ => y ^ 2 - (r15 ^ 2 - 4)) (2 * x) x := by
      have h := (hasDerivAt_pow 2 x).sub_const (r15 ^ 2 - 4)
      exact h.congr_deriv (by ring)
    have hden : HasDerivAt (fun y : ℝ => 2 * y ^ 2 * r15) (4 * x * r15) x := by
      have h := ((hasDerivAt_pow 2 x).const_mul 2).mul_const r15
      exact h.congr_deriv (by ring)
    have hq := hnum.div hden (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hx)) r15_pos.ne')
    exact hq.congr_deriv (by unfold gpp; field_simp [hx, r15_pos.ne']; ring)
  have hφ1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht => by
    have hga : HasDerivAt (fun s => g (a s)) (gp (a t) * d) t :=
      (has_g (a t) (ha_pos t ht).ne').comp t (has_a t)
    have hb := hg_bnd t ht
    have harc := (Real.hasDerivAt_arccos (by linarith) (by linarith)).comp t hga
    exact harc.congr_deriv (by dsimp [φ']; ring)
  have hφ2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' t) t := fun t ht => by
    have hga : HasDerivAt (fun s => g (a s)) (gp (a t) * d) t :=
      (has_g (a t) (ha_pos t ht).ne').comp t (has_a t)
    have hgpa : HasDerivAt (fun s => gp (a s)) (gpp (a t) * d) t :=
      (has_gp (a t) (ha_pos t ht).ne').comp t (has_a t)
    have hnum : HasDerivAt (fun s => -(gp (a s) * d)) (-(gpp (a t) * d * d)) t :=
      (hgpa.mul_const d).neg
    have hs2 : HasDerivAt (fun s => 1 - g (a s) ^ 2) (-(2 * g (a t) * (gp (a t) * d))) t := by
      have hsq : HasDerivAt (fun s => g (a s) ^ 2) (2 * g (a t) * (gp (a t) * d)) t :=
        (hga.fun_pow 2).congr_deriv (by ring)
      exact hsq.const_sub 1
    have hs2_pos := h1mg2_pos t ht
    have hden : HasDerivAt (fun s => Real.sqrt (1 - g (a s) ^ 2))
        (-(2 * g (a t) * (gp (a t) * d)) / (2 * Real.sqrt (1 - g (a t) ^ 2))) t :=
      hs2.sqrt hs2_pos.ne'
    have hsq_pos : 0 < Real.sqrt (1 - g (a t) ^ 2) := Real.sqrt_pos.mpr hs2_pos
    have hq := hnum.div hden hsq_pos.ne'
    exact hq.congr_deriv (by
      dsimp [φ'']
      have hsq_eq : Real.sqrt (1 - g (a t) ^ 2) ^ 2 = 1 - g (a t) ^ 2 := Real.sq_sqrt hs2_pos.le
      field_simp [hsq_pos.ne', hs2_pos.ne']
      rw [hsq_eq]; ring)
  have hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, -((9 / 2 : ℝ) * d ^ 2) ≤ φ'' t := fun t ht => by
    have hmem := ha_mem t ht
    have ha0 := ha_pos t ht
    have hb := hg_bnd t ht
    have hs2_pos := h1mg2_pos t ht
    have hsq_pos : 0 < Real.sqrt (1 - g (a t) ^ 2) := Real.sqrt_pos.mpr hs2_pos
    -- Bound -gp(a) ≤ 2858/10000 and gpp(a) ≤ 5123/10000 using a ≥ 167/100:
    have hmgp_le : -gp (a t) ≤ (2858 : ℝ) / 10000 := by
      unfold gp
      have hneg : -((a t ^ 2 - (r15 ^ 2 - 4)) / (2 * a t ^ 2 * r15)) =
          (r15 ^ 2 - 4 - a t ^ 2) / (2 * a t ^ 2 * r15) := by ring
      rw [hneg, div_le_iff₀ (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos ha0)) r15_pos)]
      have ha_sq : ((167 : ℝ) / 100) ^ 2 ≤ a t ^ 2 := by nlinarith
      nlinarith [r15_gt, r15_lt]
    have hmgp_nn : 0 ≤ -gp (a t) := by
      unfold gp
      have hneg : -((a t ^ 2 - (r15 ^ 2 - 4)) / (2 * a t ^ 2 * r15)) =
          (r15 ^ 2 - 4 - a t ^ 2) / (2 * a t ^ 2 * r15) := by ring
      rw [hneg]
      apply div_nonneg _ (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos ha0)) r15_pos).le
      nlinarith [r15_gt]
    have hgp_sq : gp (a t) ^ 2 ≤ ((2858 : ℝ) / 10000) ^ 2 := by nlinarith
    have hgpp_le : gpp (a t) ≤ (5123 : ℝ) / 10000 := by
      unfold gpp
      have ha3_pos : 0 < a t ^ 3 := pow_pos ha0 3
      rw [div_le_iff₀ (mul_pos ha3_pos r15_pos)]
      have ha3_ge : ((167 : ℝ) / 100) ^ 3 ≤ a t ^ 3 := by
        have hsq : ((167 : ℝ) / 100) ^ 2 ≤ a t ^ 2 := by nlinarith
        nlinarith
      nlinarith [r15_gt, r15_lt]
    have hgpp_nn : 0 ≤ gpp (a t) := by
      unfold gpp
      apply div_nonneg (by nlinarith [r15_gt]) (mul_pos (pow_pos ha0 3) r15_pos).le
    have hs2_ge : (9483804 : ℝ) / 100000000 ≤ 1 - g (a t) ^ 2 := by nlinarith
    have hsq_ge : (3079 : ℝ) / 10000 ≤ Real.sqrt (1 - g (a t) ^ 2) := by
      have hsq : ((3079 : ℝ) / 10000) ^ 2 ≤ Real.sqrt (1 - g (a t) ^ 2) ^ 2 := by
        rw [Real.sq_sqrt hs2_pos.le]; linarith
      nlinarith
    -- Prove gpp * s2 + g * gp^2 ≤ (9/2) * s2 * sqrt(s2):
    have hmain : gpp (a t) * (1 - g (a t) ^ 2) + g (a t) * gp (a t) ^ 2 ≤
        (9 / 2 : ℝ) * ((1 - g (a t) ^ 2) * Real.sqrt (1 - g (a t) ^ 2)) := by
      -- Split: gpp / sqrt(s2) + g * gp^2 / (s2 * sqrt(s2)) ≤ 9/2
      have hterm1 : gpp (a t) * (1 - g (a t) ^ 2) ≤ (5123 / 10000 : ℝ) * (1 - g (a t) ^ 2) :=
        mul_le_mul_of_nonneg_right hgpp_le hs2_pos.le
      have hterm2 : g (a t) * gp (a t) ^ 2 ≤ (9514 / 10000 : ℝ) * ((2858 / 10000 : ℝ) ^ 2) :=
        mul_le_mul hb.2 hgp_sq (sq_nonneg _) (by norm_num)
      have hden_ge : (9483804 / 100000000 : ℝ) * (3079 / 10000 : ℝ) ≤
          (1 - g (a t) ^ 2) * Real.sqrt (1 - g (a t) ^ 2) :=
        mul_le_mul hs2_ge hsq_ge (by norm_num) hs2_pos.le
      -- Wait: hterm1 has factor (1 - g^2) which can be > 9483804/10^8!
      -- Divide term1 by (1 - g^2): (5123/10000) / (3079/10000) = 5123/3079 < 1.664;
      -- remaining budget (9/2 - 5123/3079) * s2 * sqrt(s2) > 2.836 * 0.0292 = 0.0828 > 0.0777 = term2!
      have hT1 : gpp (a t) * (1 - g (a t) ^ 2) ≤
          (5123 / 3079 : ℝ) * ((1 - g (a t) ^ 2) * Real.sqrt (1 - g (a t) ^ 2)) := by
        have h1 : gpp (a t) ≤ (5123 / 3079 : ℝ) * Real.sqrt (1 - g (a t) ^ 2) := by linarith
        nlinarith [hs2_pos]
      nlinarith
    dsimp [φ'']
    rw [le_div_iff₀ (mul_pos hs2_pos hsq_pos)]
    have hmul : d ^ 2 * (gpp (a t) * (1 - g (a t) ^ 2) + g (a t) * gp (a t) ^ 2) ≤
        d ^ 2 * ((9 / 2 : ℝ) * ((1 - g (a t) ^ 2) * Real.sqrt (1 - g (a t) ^ 2))) :=
      mul_le_mul_of_nonneg_left hmain (sq_nonneg d)
    linarith
  have htay := taylor_lower_unit hφ1 hφ2 hM
  -- Evaluate φ(0) = psi rho5, φ(1) = psi (rho5 + d), and φ'(0) = (h5 / rho5) * d:
  have hφ0 : φ 0 = psi rho5 := by
    have hb := hg_bnd 0 ⟨le_rfl, by norm_num⟩
    have ha0 : a 0 = rho5 := by simp [a]
    rw [ha0] at hb
    dsimp [φ]; rw [ha0]; unfold psi g
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  have hφ1_eq : φ 1 = psi (rho5 + d) := by
    have hb := hg_bnd 1 ⟨by norm_num, le_rfl⟩
    have ha1 : a 1 = rho5 + d := by simp [a]
    rw [ha1] at hb
    dsimp [φ]; rw [ha1]; unfold psi g
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  have hφ'0 : φ' 0 = (h5 / rho5) * d := by
    dsimp [φ']
    have ha0 : a 0 = rho5 := by simp [a]
    rw [ha0]
    have hgp0 : gp rho5 = -(2 * h5 / (rho5 ^ 2 * r15)) := by
      unfold gp
      have hnum : rho5 ^ 2 - (r15 ^ 2 - 4) = -(4 * h5) := by
        rw [rho5_sq_eq_h5, r15_sq_eq_h5]; ring
      rw [hnum]
      field_simp [rho5_pos.ne', r15_pos.ne']; ring
    have hsq0 : Real.sqrt (1 - g rho5 ^ 2) = 2 / (rho5 * r15) := by
      change Real.sqrt (1 - cosPsi rho5 ^ 2) = 2 / (rho5 * r15)
      rw [cosPsi_rho5]
      have hid : 1 - ((h5 + 1) ^ 2 / (rho5 * r15)) ^ 2 = (2 / (rho5 * r15)) ^ 2 := by
        have h4 : (rho5 * r15) ^ 2 - (h5 + 1) ^ 4 = 4 := by
          have : (rho5 * r15) ^ 2 = rho5 ^ 2 * r15 ^ 2 := by ring
          rw [this, rho5_sq_eq_h5, r15_sq_eq_h5]; ring
        rw [div_pow, div_pow]
        field_simp [rho5_pos.ne', r15_pos.ne']; nlinarith
      rw [hid, Real.sqrt_sq (div_nonneg (by norm_num) (mul_pos rho5_pos r15_pos).le)]
    rw [hgp0, hsq0]
    field_simp [rho5_pos.ne', r15_pos.ne']
  rw [hφ0, hφ1_eq, hφ'0] at htay
  linarith

/-! ### Part 2: `Theta` quadratic Taylor lower bound on `[rho5 - 1/32, rho5 + 1/32]^2` -/

private lemma theta_deriv_box_bounds {x y : ℝ}
    (hx1 : (167 : ℝ) / 100 ≤ x) (hx2 : x ≤ (174 : ℝ) / 100)
    (hy1 : (167 : ℝ) / 100 ≤ y) (hy2 : y ≤ (174 : ℝ) / 100) :
    (0 < (x ^ 2 + y ^ 2 - 4) / (2 * x * y) ∧ (x ^ 2 + y ^ 2 - 4) / (2 * x * y) ≤ 2 / 5) ∧
    (0 ≤ (x ^ 2 - y ^ 2 + 4) / (2 * x ^ 2 * y) ∧ (x ^ 2 - y ^ 2 + 4) / (2 * x ^ 2 * y) ≤ 1 / 2) ∧
    (0 ≤ (y ^ 2 - x ^ 2 + 4) / (2 * x * y ^ 2) ∧ (y ^ 2 - x ^ 2 + 4) / (2 * x * y ^ 2) ≤ 1 / 2) ∧
    ((y ^ 2 - 4) / (x ^ 3 * y) ≤ 0) ∧
    ((x ^ 2 - 4) / (x * y ^ 3) ≤ 0) ∧
    (-(x ^ 2 + y ^ 2 + 4) / (2 * x ^ 2 * y ^ 2) ≤ 0 ∧
     (x ^ 2 + y ^ 2 + 4) / (2 * x ^ 2 * y ^ 2) ≤ 7 / 10) := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hx2_lo : (167 / 100 : ℝ) ^ 2 ≤ x ^ 2 := by nlinarith
  have hx2_hi : x ^ 2 ≤ (174 / 100 : ℝ) ^ 2 := by nlinarith
  have hy2_lo : (167 / 100 : ℝ) ^ 2 ≤ y ^ 2 := by nlinarith
  have hy2_hi : y ^ 2 ≤ (174 / 100 : ℝ) ^ 2 := by nlinarith
  have hxy_lo : (167 / 100 : ℝ) * (167 / 100) ≤ x * y := mul_le_mul hx1 hy1 (by norm_num) hx0.le
  have hx2y_lo : (167 / 100 : ℝ) ^ 2 * (167 / 100) ≤ x ^ 2 * y :=
    mul_le_mul hx2_lo hy1 (by norm_num) (sq_nonneg x)
  have hxy2_lo : (167 / 100 : ℝ) * (167 / 100) ^ 2 ≤ x * y ^ 2 :=
    mul_le_mul hx1 hy2_lo (by positivity) hx0.le
  have hx2y2_lo : (167 / 100 : ℝ) ^ 2 * (167 / 100) ^ 2 ≤ x ^ 2 * y ^ 2 :=
    mul_le_mul hx2_lo hy2_lo (by positivity) (sq_nonneg x)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ⟨?_, ?_⟩⟩
  · exact div_pos (by linarith) (by positivity)
  · rw [div_le_iff₀ (by positivity)]; linarith
  · exact div_nonneg (by linarith) (by positivity)
  · rw [div_le_iff₀ (by positivity)]; linarith
  · exact div_nonneg (by linarith) (by positivity)
  · rw [div_le_iff₀ (by positivity)]; linarith
  · exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  · exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  · exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  · rw [div_le_iff₀ (by positivity)]; linarith

lemma Theta_taylor_lower {da db : ℝ} (hda : |da| ≤ 1 / 32) (hdb : |db| ≤ 1 / 32) :
    2 * Real.pi / 5 - (1 / (rho5 * h5)) * (da + db) - (9 / 4 : ℝ) * (da ^ 2 + db ^ 2) ≤
    Theta (rho5 + da) (rho5 + db) := by
  let a : ℝ → ℝ := fun t => rho5 + t * da
  let b : ℝ → ℝ := fun t => rho5 + t * db
  have ha_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, (167 : ℝ) / 100 ≤ a t ∧ a t ≤ (174 : ℝ) / 100 := fun t ht =>
    box_subset_167_174 (by rw [abs_mul, abs_of_nonneg ht.1]; nlinarith [abs_nonneg da, ht.2])
  have hb_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, (167 : ℝ) / 100 ≤ b t ∧ b t ≤ (174 : ℝ) / 100 := fun t ht =>
    box_subset_167_174 (by rw [abs_mul, abs_of_nonneg ht.1]; nlinarith [abs_nonneg db, ht.2])
  have ha_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < a t := fun t ht => by linarith [(ha_mem t ht).1]
  have hb_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < b t := fun t ht => by linarith [(hb_mem t ht).1]
  let F : ℝ → ℝ := fun t => cosTheta (a t) (b t)
  let fa (x y : ℝ) : ℝ := (x ^ 2 - y ^ 2 + 4) / (2 * x ^ 2 * y)
  let fb (x y : ℝ) : ℝ := (y ^ 2 - x ^ 2 + 4) / (2 * x * y ^ 2)
  let faa (x y : ℝ) : ℝ := (y ^ 2 - 4) / (x ^ 3 * y)
  let fbb (x y : ℝ) : ℝ := (x ^ 2 - 4) / (x * y ^ 3)
  let fab (x y : ℝ) : ℝ := -(x ^ 2 + y ^ 2 + 4) / (2 * x ^ 2 * y ^ 2)
  let F' : ℝ → ℝ := fun t => fa (a t) (b t) * da + fb (a t) (b t) * db
  let F'' : ℝ → ℝ := fun t =>
    faa (a t) (b t) * da ^ 2 + 2 * fab (a t) (b t) * da * db + fbb (a t) (b t) * db ^ 2
  have hF_bnd : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < F t ∧ F t ≤ 2 / 5 := fun t ht =>
    (theta_deriv_box_bounds (ha_mem t ht).1 (ha_mem t ht).2 (hb_mem t ht).1 (hb_mem t ht).2).1
  have hs2_ge : ∀ t ∈ Set.Icc (0 : ℝ) 1, (21 : ℝ) / 25 ≤ 1 - F t ^ 2 := fun t ht => by
    have hb := hF_bnd t ht; nlinarith
  have hs2_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < 1 - F t ^ 2 := fun t ht => by linarith [hs2_ge t ht]
  have has_a : ∀ t, HasDerivAt a da t := fun t => by
    simpa [a] using ((hasDerivAt_id t).mul_const da).const_add rho5
  have has_b : ∀ t, HasDerivAt b db t := fun t => by
    simpa [b] using ((hasDerivAt_id t).mul_const db).const_add rho5
  have has_F : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt F (F' t) t := fun t ht => by
    have hp1 := ha_pos t ht; have hp2 := hb_pos t ht
    have ha2 : HasDerivAt (fun s => a s ^ 2) (2 * a t * da) t :=
      ((has_a t).fun_pow 2).congr_deriv (by ring)
    have hb2 : HasDerivAt (fun s => b s ^ 2) (2 * b t * db) t :=
      ((has_b t).fun_pow 2).congr_deriv (by ring)
    have hnum : HasDerivAt (fun s => a s ^ 2 + b s ^ 2 - 4)
        (2 * a t * da + 2 * b t * db) t := (ha2.add hb2).sub_const 4
    have hden : HasDerivAt (fun s => 2 * a s * b s)
        (2 * (da * b t + a t * db)) t :=
      (((has_a t).const_mul 2).mul (has_b t)).congr_deriv (by ring)
    have hq := hnum.div hden (by positivity)
    exact hq.congr_deriv (by dsimp [F', fa, fb]; field_simp [hp1.ne', hp2.ne']; ring)
  have has_F' : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt F' (F'' t) t := fun t ht => by
    have hp1 := ha_pos t ht; have hp2 := hb_pos t ht
    have ha2 : HasDerivAt (fun s => a s ^ 2) (2 * a t * da) t :=
      ((has_a t).fun_pow 2).congr_deriv (by ring)
    have hb2 : HasDerivAt (fun s => b s ^ 2) (2 * b t * db) t :=
      ((has_b t).fun_pow 2).congr_deriv (by ring)
    have hfa_num : HasDerivAt (fun s => a s ^ 2 - b s ^ 2 + 4)
        (2 * a t * da - 2 * b t * db) t := (ha2.sub hb2).add_const 4
    have hfa_den : HasDerivAt (fun s => 2 * a s ^ 2 * b s)
        (4 * a t * da * b t + 2 * a t ^ 2 * db) t :=
      ((ha2.const_mul 2).mul (has_b t)).congr_deriv (by ring)
    have hfa_d := (hfa_num.div hfa_den (by positivity)).mul_const da
    have hfb_num : HasDerivAt (fun s => b s ^ 2 - a s ^ 2 + 4)
        (2 * b t * db - 2 * a t * da) t := (hb2.sub ha2).add_const 4
    have hfb_den : HasDerivAt (fun s => 2 * a s * b s ^ 2)
        (2 * da * b t ^ 2 + 4 * a t * b t * db) t :=
      (((has_a t).const_mul 2).mul hb2).congr_deriv (by ring)
    have hfb_d := (hfb_num.div hfb_den (by positivity)).mul_const db
    exact (hfa_d.add hfb_d).congr_deriv (by
      dsimp [F'', faa, fbb, fab]; field_simp [hp1.ne', hp2.ne']; ring)
  let φ : ℝ → ℝ := fun t => Real.arccos (F t)
  let φ' : ℝ → ℝ := fun t => -F' t / Real.sqrt (1 - F t ^ 2)
  let φ'' : ℝ → ℝ := fun t =>
    -(F'' t * (1 - F t ^ 2) + F t * F' t ^ 2) / ((1 - F t ^ 2) * Real.sqrt (1 - F t ^ 2))
  have hφ1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht => by
    have hb := hF_bnd t ht
    have harc := (Real.hasDerivAt_arccos (by linarith) (by linarith)).comp t (has_F t ht)
    exact harc.congr_deriv (by dsimp [φ']; ring)
  have hφ2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' t) t := fun t ht => by
    have hnum := (has_F' t ht).neg
    have hs2_d : HasDerivAt (fun s => 1 - F s ^ 2) (-(2 * F t * F' t)) t := by
      have hsq : HasDerivAt (fun s => F s ^ 2) (2 * F t * F' t) t :=
        ((has_F t ht).fun_pow 2).congr_deriv (by ring)
      exact hsq.const_sub 1
    have hs2p := hs2_pos t ht
    have hden := hs2_d.sqrt hs2p.ne'
    have hsq_pos : 0 < Real.sqrt (1 - F t ^ 2) := Real.sqrt_pos.mpr hs2p
    have hq := hnum.div hden hsq_pos.ne'
    exact hq.congr_deriv (by
      dsimp [φ'']
      have hsq_eq : Real.sqrt (1 - F t ^ 2) ^ 2 = 1 - F t ^ 2 := Real.sq_sqrt hs2p.le
      field_simp [hsq_pos.ne', hs2p.ne']
      rw [hsq_eq]; ring)
  have hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, -((9 / 2 : ℝ) * (da ^ 2 + db ^ 2)) ≤ φ'' t := fun t ht => by
    have hbox := theta_deriv_box_bounds (ha_mem t ht).1 (ha_mem t ht).2 (hb_mem t ht).1 (hb_mem t ht).2
    have hb : 0 < F t ∧ F t ≤ 2 / 5 := hbox.1
    have hfa_nn : 0 ≤ fa (a t) (b t) := hbox.2.1.1
    have hfa_le : fa (a t) (b t) ≤ 1 / 2 := hbox.2.1.2
    have hfb_nn : 0 ≤ fb (a t) (b t) := hbox.2.2.1.1
    have hfb_le : fb (a t) (b t) ≤ 1 / 2 := hbox.2.2.1.2
    have hfaa_neg : faa (a t) (b t) ≤ 0 := hbox.2.2.2.1
    have hfbb_neg : fbb (a t) (b t) ≤ 0 := hbox.2.2.2.2.1
    have hfab_neg : fab (a t) (b t) ≤ 0 := hbox.2.2.2.2.2.1
    have hmfab_le : -fab (a t) (b t) ≤ 7 / 10 := by
      have h := hbox.2.2.2.2.2.2
      dsimp [fab]; linarith [show -(-(a t ^ 2 + b t ^ 2 + 4) / (2 * a t ^ 2 * b t ^ 2)) =
        (a t ^ 2 + b t ^ 2 + 4) / (2 * a t ^ 2 * b t ^ 2) by ring]
    have hs2g := hs2_ge t ht
    have hs2p := hs2_pos t ht
    have hsq_pos : 0 < Real.sqrt (1 - F t ^ 2) := Real.sqrt_pos.mpr hs2p
    have hsq_ge : (4 : ℝ) / 5 ≤ Real.sqrt (1 - F t ^ 2) := by
      have : ((4 : ℝ) / 5) ^ 2 ≤ Real.sqrt (1 - F t ^ 2) ^ 2 := by
        rw [Real.sq_sqrt hs2p.le]; linarith
      nlinarith
    have hF''_ub : F'' t ≤ (7 / 10 : ℝ) * (da ^ 2 + db ^ 2) := by
      dsimp [F'']
      have h1 : faa (a t) (b t) * da ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hfaa_neg (sq_nonneg da)
      have h2 : fbb (a t) (b t) * db ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hfbb_neg (sq_nonneg db)
      have h3 : 2 * fab (a t) (b t) * da * db ≤ (-fab (a t) (b t)) * (da ^ 2 + db ^ 2) := by
        have hid : (-fab (a t) (b t)) * (da ^ 2 + db ^ 2) - 2 * fab (a t) (b t) * da * db =
            (-fab (a t) (b t)) * (da + db) ^ 2 := by ring
        have hnn : 0 ≤ (-fab (a t) (b t)) * (da + db) ^ 2 :=
          mul_nonneg (by linarith) (sq_nonneg _)
        linarith
      have h4 : (-fab (a t) (b t)) * (da ^ 2 + db ^ 2) ≤ (7 / 10 : ℝ) * (da ^ 2 + db ^ 2) :=
        mul_le_mul_of_nonneg_right hmfab_le (by positivity)
      linarith
    have hF'_sq : F' t ^ 2 ≤ (1 / 2 : ℝ) * (da ^ 2 + db ^ 2) := by
      dsimp [F']
      have hcs : (fa (a t) (b t) * da + fb (a t) (b t) * db) ^ 2 ≤
          2 * (fa (a t) (b t) ^ 2 * da ^ 2 + fb (a t) (b t) ^ 2 * db ^ 2) := by
        have hid : 2 * (fa (a t) (b t) ^ 2 * da ^ 2 + fb (a t) (b t) ^ 2 * db ^ 2) -
            (fa (a t) (b t) * da + fb (a t) (b t) * db) ^ 2 =
            (fa (a t) (b t) * da - fb (a t) (b t) * db) ^ 2 := by ring
        linarith [sq_nonneg (fa (a t) (b t) * da - fb (a t) (b t) * db)]
      have hfa2 : fa (a t) (b t) ^ 2 ≤ 1 / 4 := by
        calc fa (a t) (b t) ^ 2 = fa (a t) (b t) * fa (a t) (b t) := sq _
          _ ≤ (1 / 2) * (1 / 2) := mul_le_mul hfa_le hfa_le hfa_nn (by norm_num)
          _ = 1 / 4 := by norm_num
      have hfb2 : fb (a t) (b t) ^ 2 ≤ 1 / 4 := by
        calc fb (a t) (b t) ^ 2 = fb (a t) (b t) * fb (a t) (b t) := sq _
          _ ≤ (1 / 2) * (1 / 2) := mul_le_mul hfb_le hfb_le hfb_nn (by norm_num)
          _ = 1 / 4 := by norm_num
      have ha_t : fa (a t) (b t) ^ 2 * da ^ 2 ≤ (1 / 4 : ℝ) * da ^ 2 :=
        mul_le_mul_of_nonneg_right hfa2 (sq_nonneg da)
      have hb_t : fb (a t) (b t) ^ 2 * db ^ 2 ≤ (1 / 4 : ℝ) * db ^ 2 :=
        mul_le_mul_of_nonneg_right hfb2 (sq_nonneg db)
      linarith
    have hnum_ub : F'' t * (1 - F t ^ 2) + F t * F' t ^ 2 ≤
        (9 / 2 : ℝ) * (da ^ 2 + db ^ 2) * ((1 - F t ^ 2) * Real.sqrt (1 - F t ^ 2)) := by
      have hT1 : F'' t * (1 - F t ^ 2) ≤ (7 / 10 : ℝ) * (da ^ 2 + db ^ 2) * (1 - F t ^ 2) :=
        mul_le_mul_of_nonneg_right hF''_ub hs2p.le
      have hT2 : F t * F' t ^ 2 ≤ (2 / 5 : ℝ) * ((1 / 2 : ℝ) * (da ^ 2 + db ^ 2)) :=
        mul_le_mul hb.2 hF'_sq (sq_nonneg _) (by norm_num)
      -- Since sqrt(s2) ≥ 4/5 and s2 ≥ 21/25,
      -- (9/2)*s2*sqrt(s2) ≥ (7/10)*s2 + (9/2 * 4/5 - 7/10)*s2 = (7/10)*s2 + (29/10)*s2 ≥ (7/10)*s2 + 2.43 > (7/10)*s2 + 0.2!
      have hs2_mul : (7 / 10 : ℝ) * (1 - F t ^ 2) + (1 / 5 : ℝ) ≤
          (9 / 2 : ℝ) * ((1 - F t ^ 2) * Real.sqrt (1 - F t ^ 2)) := by
        have h1 : (9 / 2 : ℝ) * ((1 - F t ^ 2) * (4 / 5 : ℝ)) ≤
            (9 / 2 : ℝ) * ((1 - F t ^ 2) * Real.sqrt (1 - F t ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq_ge hs2p.le) (by norm_num)
        linarith
      have hdad_nn : 0 ≤ da ^ 2 + db ^ 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hs2_mul hdad_nn
      linarith
    dsimp [φ'']
    rw [le_div_iff₀ (mul_pos hs2p hsq_pos)]
    linarith
  have htay := taylor_lower_unit hφ1 hφ2 hM
  -- Evaluate φ(0) = 2π/5, φ(1) = Theta (rho5 + da) (rho5 + db), and φ'(0) = -(1/(rho5*h5))*(da + db):
  have hφ0 : φ 0 = 2 * Real.pi / 5 := by
    have hb := hF_bnd 0 ⟨le_rfl, by norm_num⟩
    have ha0 : a 0 = rho5 := by simp [a]
    have hb0 : b 0 = rho5 := by simp [b]
    rw [← Theta_rho5_rho5]; unfold Theta; dsimp [φ, F] at hb ⊢
    rw [ha0, hb0] at hb ⊢
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  have hφ1_eq : φ 1 = Theta (rho5 + da) (rho5 + db) := by
    have hb := hF_bnd 1 ⟨by norm_num, le_rfl⟩
    have ha1 : a 1 = rho5 + da := by simp [a]
    have hb1 : b 1 = rho5 + db := by simp [b]
    unfold Theta; dsimp [φ, F] at hb ⊢
    rw [ha1, hb1] at hb ⊢
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  have hφ'0 : φ' 0 = -(1 / (rho5 * h5)) * (da + db) := by
    dsimp [φ', F', fa, fb]
    have ha0 : a 0 = rho5 := by simp [a]
    have hb0 : b 0 = rho5 := by simp [b]
    rw [ha0, hb0]
    have hF0_sq : 1 - F 0 ^ 2 = (2 * h5 / rho5 ^ 2) ^ 2 := by
      dsimp [F]; rw [ha0, hb0]; unfold cosTheta
      have hne : rho5 ≠ 0 := rho5_pos.ne'
      have hr : rho5 ^ 2 = 1 + h5 ^ 2 := rho5_sq_eq_h5
      field_simp [hne]
      nlinarith [hr]
    have hsq0 : Real.sqrt (1 - F 0 ^ 2) = 2 * h5 / rho5 ^ 2 := by
      rw [hF0_sq, Real.sqrt_sq (div_nonneg (mul_nonneg (by norm_num) h5_pos.le) (sq_nonneg rho5))]
    rw [hsq0]
    field_simp [rho5_pos.ne', h5_pos.ne']
    ring
  rw [hφ0, hφ1_eq, hφ'0] at htay
  linarith

/-! ### Part 3: Odd-5-Cycle Impossibility Theorem (Lemma 5) -/

/-- Pure algebra: for any 5 real numbers `d : Fin 5 → ℝ`, with `s k = d k + d (k + 1 mod 5)`,
    `2 * ∑ |d k| ≤ 5 * ∑ |s k|`. -/
lemma odd_five_cycle_abs_ineq (d : Fin 5 → ℝ) :
    2 * (∑ j : Fin 5, |d j|) ≤ 5 * (∑ k : Fin 5, |d k + d ⟨(k.val + 1) % 5, Nat.mod_lt _ (by omega)⟩|) := by
  have hpt : ∀ j : Fin 5,
      2 * |d j| ≤ ∑ k : Fin 5, |d k + d ⟨(k.val + 1) % 5, Nat.mod_lt _ (by omega)⟩| := by
    intro j
    let s : Fin 5 → ℝ := fun k => d k + d ⟨(k.val + 1) % 5, Nat.mod_lt _ (by omega)⟩
    have hid : ∀ j : Fin 5, 2 * d j =
        s j - s ⟨(j.val + 1) % 5, Nat.mod_lt _ (by omega)⟩ +
        s ⟨(j.val + 2) % 5, Nat.mod_lt _ (by omega)⟩ -
        s ⟨(j.val + 3) % 5, Nat.mod_lt _ (by omega)⟩ +
        s ⟨(j.val + 4) % 5, Nat.mod_lt _ (by omega)⟩ := by
      intro j; fin_cases j <;> dsimp [s] <;> ring
    have hsum_eq : ∑ k : Fin 5, |s k| =
        |s j| + |s ⟨(j.val + 1) % 5, Nat.mod_lt _ (by omega)⟩| +
        |s ⟨(j.val + 2) % 5, Nat.mod_lt _ (by omega)⟩| +
        |s ⟨(j.val + 3) % 5, Nat.mod_lt _ (by omega)⟩| +
        |s ⟨(j.val + 4) % 5, Nat.mod_lt _ (by omega)⟩| := by
      fin_cases j <;> simp [Fin.sum_univ_five] <;> ring
    set s0 := s j
    set s1 := s ⟨(j.val + 1) % 5, Nat.mod_lt _ (by omega)⟩
    set s2 := s ⟨(j.val + 2) % 5, Nat.mod_lt _ (by omega)⟩
    set s3 := s ⟨(j.val + 3) % 5, Nat.mod_lt _ (by omega)⟩
    set s4 := s ⟨(j.val + 4) % 5, Nat.mod_lt _ (by omega)⟩
    have htri : |2 * d j| ≤ |s0| + |s1| + |s2| + |s3| + |s4| := by
      have hidj : 2 * d j = s0 - s1 + s2 - s3 + s4 := hid j
      rw [hidj]
      calc |s0 - s1 + s2 - s3 + s4|
          ≤ |s0 - s1 + s2 - s3| + |s4| := abs_add_le _ _
        _ ≤ (|s0 - s1 + s2| + |s3|) + |s4| := by linarith [abs_sub (s0 - s1 + s2) s3]
        _ ≤ ((|s0 - s1| + |s2|) + |s3|) + |s4| := by linarith [abs_add_le (s0 - s1) s2]
        _ ≤ (((|s0| + |s1|) + |s2|) + |s3|) + |s4| := by linarith [abs_sub s0 s1]
    have habs2 : |2 * d j| = 2 * |d j| := by rw [abs_mul, abs_of_pos (by norm_num)]
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ => hpt j
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  simpa using hsum

/-- **Lemma 5 (Exact Local Optimality Theorem):**
    No strict 5-sector configuration with `a k ∈ [rho5 - 1/32, rho5 + 1/32]` can have all 5 sector
    gaps strictly exceeding BOTH `Theta (a k) (a (k+1))` and `th0 + psi (a k) + psi (a (k+1))`
    while summing to `2 * π`. -/
lemma lemma5_local_22222_impossible (a gap : Fin 5 → ℝ)
    (ha : ∀ k : Fin 5, |a k - rho5| ≤ 1 / 32)
    (hsum : ∑ k : Fin 5, gap k = 2 * Real.pi)
    (hTh : ∀ k : Fin 5, Theta (a k) (a ⟨(k.val + 1) % 5, Nat.mod_lt _ (by omega)⟩) < gap k)
    (hPsi : ∀ k : Fin 5, th0 + psi (a k) + psi (a ⟨(k.val + 1) % 5, Nat.mod_lt _ (by omega)⟩) < gap k) :
    False := by
  let d : Fin 5 → ℝ := fun k => a k - rho5
  let c1 : ℝ := 1 / (rho5 * h5)
  let c2 : ℝ := h5 / rho5
  have hc1_lt_c2 : c1 < c2 := by
    dsimp [c1, c2]
    rw [div_lt_div_iff₀ (mul_pos rho5_pos h5_pos) rho5_pos]
    have : 1 < h5 ^ 2 := by nlinarith [h5_gt]
    nlinarith [rho5_pos]
  have hc1_gt : (9 : ℝ) / 64 < (2 / 5 : ℝ) * c1 := by
    dsimp [c1]
    have hprod_lt : rho5 * h5 < (24 : ℝ) / 10 := by nlinarith [rho5_lt, h5_lt, rho5_pos, h5_pos]
    have hc1_lb : (10 : ℝ) / 24 < 1 / (rho5 * h5) := by
      rw [div_lt_div_iff₀ (by norm_num) (mul_pos rho5_pos h5_pos)]; linarith
    linarith
  have hsec : ∀ k : Fin 5,
      2 * Real.pi / 5 + c1 * |d k + d ⟨(k.val + 1) % 5, Nat.mod_lt _ (by omega)⟩| -
      (9 / 4 : ℝ) * (d k ^ 2 + d ⟨(k.val + 1) % 5, Nat.mod_lt _ (by omega)⟩ ^ 2) < gap k := by
    intro k
    set k' : Fin 5 := ⟨(k.val + 1) % 5, Nat.mod_lt _ (by omega)⟩
    have ha_eq : a k = rho5 + d k := by dsimp [d]; ring
    have ha'_eq : a k' = rho5 + d k' := by dsimp [d]; ring
    have hT := Theta_taylor_lower (ha k) (ha k')
    have hP1 := psi_taylor_lower (ha k)
    have hP2 := psi_taylor_lower (ha k')
    have hsum_psi := th0_add_two_psi_rho5
    have h1 : 2 * Real.pi / 5 - c1 * (d k + d k') - (9 / 4 : ℝ) * (d k ^ 2 + d k' ^ 2) < gap k := by
      have hgt := hTh k
      rw [ha_eq, ha'_eq] at hgt
      dsimp [c1]; linarith
    have h2 : 2 * Real.pi / 5 + c2 * (d k + d k') - (9 / 4 : ℝ) * (d k ^ 2 + d k' ^ 2) < gap k := by
      have hgt := hPsi k
      rw [ha_eq, ha'_eq] at hgt
      dsimp [c2]; linarith
    by_cases hs : 0 ≤ d k + d k'
    · rw [abs_of_nonneg hs]
      have : c1 * (d k + d k') ≤ c2 * (d k + d k') := mul_le_mul_of_nonneg_right hc1_lt_c2.le hs
      linarith
    · push Not at hs
      rw [abs_of_neg hs]
      linarith
  have htot := Finset.sum_lt_sum_of_nonempty (s := Finset.univ)
    (by rw [Finset.univ_nonempty_iff]; exact ⟨0⟩) (fun k _ => hsec k)
  rw [hsum] at htot
  -- Split the LHS sum into 2π + c1 * ∑ |s_k| - (9/2) * ∑ d_k^2:
  have hshift_sq : (∑ k : Fin 5, d ⟨(k.val + 1) % 5, Nat.mod_lt _ (by omega)⟩ ^ 2) =
      ∑ k : Fin 5, d k ^ 2 := by
    simp [Fin.sum_univ_five]; ring
  have hlhs_eq :
      (∑ k : Fin 5,
        (2 * Real.pi / 5 + c1 * |d k + d ⟨(k.val + 1) % 5, Nat.mod_lt _ (by omega)⟩| -
          (9 / 4 : ℝ) * (d k ^ 2 + d ⟨(k.val + 1) % 5, Nat.mod_lt _ (by omega)⟩ ^ 2))) =
      2 * Real.pi +
      c1 * (∑ k : Fin 5, |d k + d ⟨(k.val + 1) % 5, Nat.mod_lt _ (by omega)⟩|) -
      (9 / 2 : ℝ) * (∑ k : Fin 5, d k ^ 2) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hshift_sq]; push_cast; ring
  rw [hlhs_eq] at htot
  -- Compare c1 * ∑ |s_k| ≥ (2/5) * c1 * ∑ |d_j| ≥ (9/64) * ∑ |d_j| ≥ (9/2) * ∑ d_j^2!
  have hodd := odd_five_cycle_abs_ineq d
  have hc1_pos : 0 < c1 := div_pos one_pos (mul_pos rho5_pos h5_pos)
  have h1 : (2 / 5 : ℝ) * c1 * (∑ j : Fin 5, |d j|) ≤
      c1 * (∑ k : Fin 5, |d k + d ⟨(k.val + 1) % 5, Nat.mod_lt _ (by omega)⟩|) := by
    nlinarith
  have hsq_le : (∑ j : Fin 5, d j ^ 2) ≤ (1 / 32 : ℝ) * (∑ j : Fin 5, |d j|) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have hj : |d j| ≤ 1 / 32 := ha j
    have hsq : d j ^ 2 = |d j| * |d j| := by rw [← sq, sq_abs]
    rw [hsq]
    exact mul_le_mul_of_nonneg_right hj (abs_nonneg _)
  have habs_nn : 0 ≤ ∑ j : Fin 5, |d j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  have h2 : (9 / 2 : ℝ) * (∑ j : Fin 5, d j ^ 2) ≤ (2 / 5 : ℝ) * c1 * (∑ j : Fin 5, |d j|) := by
    have hA : (9 / 2 : ℝ) * (∑ j : Fin 5, d j ^ 2) ≤ (9 / 64 : ℝ) * (∑ j : Fin 5, |d j|) := by
      linarith
    have hB : (9 / 64 : ℝ) * (∑ j : Fin 5, |d j|) ≤ (2 / 5 : ℝ) * c1 * (∑ j : Fin 5, |d j|) :=
      mul_le_mul_of_nonneg_right hc1_gt.le habs_nn
    linarith
  linarith

end Circles15
