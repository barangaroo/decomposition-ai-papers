import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Circles15.Defs

/-!
# Certified pure-`Nat` lower bounds for `Real.arccos`, `Theta`, `psi`, and `th0`

Using the exact half-angle identities on `x ∈ [-1, 1]`:
- `Real.arccos x = 2 * Real.arcsin √((1 - x) / 2)`
- `Real.arccos x = Real.pi - 2 * Real.arcsin √((1 + x) / 2)`

We prove:
1. `P8_le_two_arcsin`: `∀ u ∈ [0, 1], P8 u ≤ 2 * Real.arcsin u`
2. `two_arcsin_le_P8_plus`: `∀ v ∈ [0, 1/√2], 2 * Real.arcsin v ≤ P8 v + v^17 / 20`
3. Soundness of the pure-`Nat` scale `S = 2^24` evaluators `p8Lo`, `p8Hi`, and the hint-checked
   edge evaluators for `th0`, `psi(a)`, and `Theta(a, b)` on boxes!
-/

namespace Circles15

/-! ### Exact real polynomial bounds for `2 * Real.arcsin` -/

noncomputable def P8 (u : ℝ) : ℝ :=
  2 * u + u ^ 3 / 3 + 3 * u ^ 5 / 20 + 5 * u ^ 7 / 56 + 35 * u ^ 9 / 576 +
  63 * u ^ 11 / 1408 + 231 * u ^ 13 / 6656 + 143 * u ^ 15 / 5120

private noncomputable def T7 (w : ℝ) : ℝ :=
  1 + w / 2 + 3 * w ^ 2 / 8 + 5 * w ^ 3 / 16 + 35 * w ^ 4 / 128 +
  63 * w ^ 5 / 256 + 231 * w ^ 6 / 1024 + 429 * w ^ 7 / 2048

private lemma hasDerivAt_P8 (u : ℝ) : HasDerivAt P8 (2 * T7 (u ^ 2)) u := by
  unfold P8 T7
  have h := (((((((hasDerivAt_id u |>.const_mul 2).add
    ((hasDerivAt_pow 3 u).div_const 3)).add
    (((hasDerivAt_pow 5 u).const_mul 3).div_const 20)).add
    (((hasDerivAt_pow 7 u).const_mul 5).div_const 56)).add
    (((hasDerivAt_pow 9 u).const_mul 35).div_const 576)).add
    (((hasDerivAt_pow 11 u).const_mul 63).div_const 1408)).add
    (((hasDerivAt_pow 13 u).const_mul 231).div_const 6656)).add
    (((hasDerivAt_pow 15 u).const_mul 143).div_const 5120)
  exact h.congr_deriv (by ring)

private lemma T7_poly_lo (w : ℝ) (hw : 0 ≤ w) : (1 - w) * T7 w ^ 2 ≤ 1 := by
  have hid : 1 - (1 - w) * T7 w ^ 2 =
      (6435 / 16384 : ℝ) * w ^ 8 + (715 / 4096) * w ^ 9 + (3861 / 32768) * w ^ 10 +
      (2925 / 32768) * w ^ 11 + (75075 / 1048576) * w ^ 12 + (31185 / 524288) * w ^ 13 +
      (212355 / 4194304) * w ^ 14 + (184041 / 4194304) * w ^ 15 := by
    unfold T7; ring
  have hpos : 0 ≤ 1 - (1 - w) * T7 w ^ 2 := by rw [hid]; positivity
  linarith

private lemma T7_poly_hi (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1 / 2) :
    1 ≤ (1 - w) * (T7 w + (17 / 40 : ℝ) * w ^ 8) ^ 2 := by
  set y : ℝ := 2 * w
  have hy0 : 0 ≤ y := by linarith
  have hy1 : 0 ≤ 1 - y := by linarith
  have hid : (1 - w) * (T7 w + (17 / 40 : ℝ) * w ^ 8) ^ 2 - 1 =
      w ^ 8 * ((37457 / 81920 : ℝ) * (1 - y) ^ 9 +
        (62511 / 16384) * y * (1 - y) ^ 8 +
        (9179191 / 655360) * y ^ 2 * (1 - y) ^ 7 +
        (38802913 / 1310720) * y ^ 3 * (1 - y) ^ 6 +
        (3316405681 / 83886080) * y ^ 4 * (1 - y) ^ 5 +
        (18016877 / 524288) * y ^ 5 * (1 - y) ^ 4 +
        (5161154653 / 268435456) * y ^ 6 * (1 - y) ^ 3 +
        (3510441349 / 536870912) * y ^ 7 * (1 - y) ^ 2 +
        (3928578263 / 3355443200) * y ^ 8 * (1 - y) +
        (975081001 / 13421772800) * y ^ 9) := by
    unfold T7; simp only [y]; ring
  have hpos : 0 ≤ (1 - w) * (T7 w + (17 / 40 : ℝ) * w ^ 8) ^ 2 - 1 := by
    rw [hid]; positivity
  linarith

lemma P8_le_two_arcsin {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    P8 u ≤ 2 * Real.arcsin u := by
  let g : ℝ → ℝ := fun t => 2 * Real.arcsin t - P8 t
  have hcont : ContinuousOn g (Set.Icc 0 1) := by
    apply ContinuousOn.sub
    · exact (Real.continuous_arcsin.const_mul 2).continuousOn
    · unfold P8; fun_prop
  have hderiv : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1), 0 ≤ deriv g t := by
    intro t ht
    rw [interior_Icc] at ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := ht.2
    have hsq : t ^ 2 < 1 := by nlinarith
    have hsub_pos : 0 < 1 - t ^ 2 := by linarith
    have has_as : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - t ^ 2)) t := by
      have h := Real.hasDerivAt_arcsin (by linarith : t ≠ -1) (by linarith : t ≠ 1)
      simpa using h
    have has_g : HasDerivAt g (2 * (1 / Real.sqrt (1 - t ^ 2)) - 2 * T7 (t ^ 2)) t :=
      (has_as.const_mul 2).sub (hasDerivAt_P8 t)
    rw [has_g.deriv]
    have hT_nonneg : 0 ≤ T7 (t ^ 2) := by unfold T7; positivity
    have hsqrt_pos : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr hsub_pos
    have hpoly : (1 - t ^ 2) * T7 (t ^ 2) ^ 2 ≤ 1 := T7_poly_lo (t ^ 2) (sq_nonneg t)
    have hprod : Real.sqrt (1 - t ^ 2) * T7 (t ^ 2) ≤ 1 := by
      have hsq2 : (Real.sqrt (1 - t ^ 2) * T7 (t ^ 2)) ^ 2 ≤ 1 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hsub_pos.le]; linarith
      nlinarith [mul_nonneg hsqrt_pos.le hT_nonneg]
    have hdiv : T7 (t ^ 2) ≤ 1 / Real.sqrt (1 - t ^ 2) := by
      rw [le_div_iff₀ hsqrt_pos]; linarith
    linarith
  have hmono : MonotoneOn g (Set.Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hcont
      (fun t ht => by
        rw [interior_Icc] at ht
        have has_as : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - t ^ 2)) t := by
          have h := Real.hasDerivAt_arcsin (by linarith [ht.1] : t ≠ -1) (by linarith [ht.2] : t ≠ 1)
          simpa using h
        exact ((has_as.const_mul 2).sub (hasDerivAt_P8 t)).differentiableAt.differentiableWithinAt)
      hderiv
  have hg0 : g 0 = 0 := by simp [g, P8]
  have hle : g 0 ≤ g u := hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu1⟩ hu0
  linarith

lemma two_arcsin_le_P8_plus {v : ℝ} (hv0 : 0 ≤ v) (hv2 : v ^ 2 ≤ 1 / 2) :
    2 * Real.arcsin v ≤ P8 v + v ^ 17 / 20 := by
  let b : ℝ := Real.sqrt (1 / 2)
  have hb0 : 0 < b := Real.sqrt_pos.mpr (by norm_num)
  have hb_sq : b ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hvb : v ≤ b := by nlinarith
  have hb1 : b < 1 := by nlinarith
  let h : ℝ → ℝ := fun t => P8 t + t ^ 17 / 20 - 2 * Real.arcsin t
  have hcont : ContinuousOn h (Set.Icc 0 b) := by
    apply ContinuousOn.sub
    · unfold P8; fun_prop
    · exact (Real.continuous_arcsin.const_mul 2).continuousOn
  have hderiv : ∀ t ∈ interior (Set.Icc 0 b), 0 ≤ deriv h t := by
    intro t ht
    rw [interior_Icc] at ht
    have ht0 : 0 < t := ht.1
    have htb : t < b := ht.2
    have ht_sq : t ^ 2 ≤ 1 / 2 := by nlinarith
    have hsub_pos : 0 < 1 - t ^ 2 := by linarith
    have has_as : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - t ^ 2)) t := by
      have ha := Real.hasDerivAt_arcsin (by linarith : t ≠ -1) (by linarith : t ≠ 1)
      simpa using ha
    have has_p17 : HasDerivAt (fun x : ℝ => x ^ 17 / 20) ((17 : ℝ) * t ^ 16 / 20) t := by
      simpa using (hasDerivAt_pow 17 t).div_const 20
    have has_h : HasDerivAt h
        (2 * (T7 (t ^ 2) + (17 / 40 : ℝ) * (t ^ 2) ^ 8) - 2 * (1 / Real.sqrt (1 - t ^ 2))) t := by
      have hh := ((hasDerivAt_P8 t).add has_p17).sub (has_as.const_mul 2)
      exact hh.congr_deriv (by ring)
    rw [has_h.deriv]
    have hT_nonneg : 0 ≤ T7 (t ^ 2) + (17 / 40 : ℝ) * (t ^ 2) ^ 8 := by unfold T7; positivity
    have hsqrt_pos : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr hsub_pos
    have hpoly := T7_poly_hi (t ^ 2) (sq_nonneg t) ht_sq
    have hprod : 1 ≤ Real.sqrt (1 - t ^ 2) * (T7 (t ^ 2) + (17 / 40 : ℝ) * (t ^ 2) ^ 8) := by
      have hsq2 : 1 ^ 2 ≤ (Real.sqrt (1 - t ^ 2) * (T7 (t ^ 2) + (17 / 40 : ℝ) * (t ^ 2) ^ 8)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hsub_pos.le]; linarith
      nlinarith [mul_nonneg hsqrt_pos.le hT_nonneg]
    have hdiv : 1 / Real.sqrt (1 - t ^ 2) ≤ T7 (t ^ 2) + (17 / 40 : ℝ) * (t ^ 2) ^ 8 := by
      rw [div_le_iff₀ hsqrt_pos]; linarith
    linarith
  have hmono : MonotoneOn h (Set.Icc 0 b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 b) hcont
      (fun t ht => by
        rw [interior_Icc] at ht
        have has_as : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - t ^ 2)) t := by
          have ha := Real.hasDerivAt_arcsin (by linarith [ht.1] : t ≠ -1) (by linarith [ht.2, hb1] : t ≠ 1)
          simpa using ha
        have has_p17 : HasDerivAt (fun x : ℝ => x ^ 17 / 20) ((17 : ℝ) * t ^ 16 / 20) t := by
          simpa using (hasDerivAt_pow 17 t).div_const 20
        exact (((hasDerivAt_P8 t).add has_p17).sub (has_as.const_mul 2)).differentiableAt.differentiableWithinAt)
      hderiv
  have hh0 : h 0 = 0 := by simp [h, P8]
  have hle : h 0 ≤ h v := hmono ⟨le_rfl, hb0.le⟩ ⟨hv0, hvb⟩ hv0
  dsimp [h] at hh0 hle
  linarith

/-! ### Half-angle identities connecting `Real.arccos` to `2 * Real.arcsin` -/

lemma arccos_eq_two_arcsin {x : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
    Real.arccos x = 2 * Real.arcsin (Real.sqrt ((1 - x) / 2)) := by
  set θ := Real.arccos x
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg x
  have hθpi : θ ≤ Real.pi := Real.arccos_le_pi x
  have hcos : Real.cos θ = x := Real.cos_arccos hx1 hx2
  have hsin_nonneg : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsin_sq : Real.sin (θ / 2) ^ 2 = (1 - x) / 2 := by
    have h2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have := Real.cos_two_mul' (θ / 2)
      have hss := Real.sin_sq_add_cos_sq (θ / 2)
      have hmul : 2 * (θ / 2) = θ := by ring
      rw [hmul] at this
      linarith
    linarith
  have hsin_eq : Real.sin (θ / 2) = Real.sqrt ((1 - x) / 2) := by
    rw [← hsin_sq, Real.sqrt_sq hsin_nonneg]
  rw [← hsin_eq, Real.arcsin_sin (by linarith) (by linarith)]
  ring

lemma arccos_eq_pi_sub_two_arcsin {x : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
    Real.arccos x = Real.pi - 2 * Real.arcsin (Real.sqrt ((1 + x) / 2)) := by
  have h1 := Real.arccos_neg x
  have h2 := arccos_eq_two_arcsin (x := -x) (by linarith) (by linarith)
  have h3 : (1 - -x) / 2 = (1 + x) / 2 := by ring
  rw [h3] at h2
  linarith

lemma P8_le_arccos {x u : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 1)
    (hu0 : 0 ≤ u) (hu_sq : u ^ 2 ≤ (1 - x) / 2) :
    P8 u ≤ Real.arccos x := by
  rw [arccos_eq_two_arcsin hx1 hx2]
  have hu1 : u ≤ 1 := by nlinarith
  have hu_le : u ≤ Real.sqrt ((1 - x) / 2) := by
    have hsq : Real.sqrt ((1 - x) / 2) ^ 2 = (1 - x) / 2 := Real.sq_sqrt (by linarith)
    nlinarith [Real.sqrt_nonneg ((1 - x) / 2)]
  calc P8 u ≤ 2 * Real.arcsin u := P8_le_two_arcsin hu0 hu1
    _ ≤ 2 * Real.arcsin (Real.sqrt ((1 - x) / 2)) := by
        linarith [Real.arcsin_le_arcsin hu_le]

lemma pi_sub_P8_plus_le_arccos {x v : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 1)
    (hv0 : 0 ≤ v) (hv_half : v ^ 2 ≤ 1 / 2) (hv_sq : (1 + x) / 2 ≤ v ^ 2) :
    Real.pi - (P8 v + v ^ 17 / 20) ≤ Real.arccos x := by
  rw [arccos_eq_pi_sub_two_arcsin hx1 hx2]
  have hv_ge : Real.sqrt ((1 + x) / 2) ≤ v := by
    have hsq : Real.sqrt ((1 + x) / 2) ^ 2 = (1 + x) / 2 := Real.sq_sqrt (by linarith)
    nlinarith [Real.sqrt_nonneg ((1 + x) / 2)]
  have hmono : Real.arcsin (Real.sqrt ((1 + x) / 2)) ≤ Real.arcsin v :=
    Real.arcsin_le_arcsin hv_ge
  have hup := two_arcsin_le_P8_plus hv0 hv_half
  linarith

/-! ### Pure-`Nat` evaluators at scale `S = 2^24` -/

def SCALE : Nat := 16777216
def QR : Nat := 65536
def R15_SCALE : Nat := 100000000
def R15_HI_N : Nat := 352135697
def PI_LO_N : Nat := 52707167       -- floor(3.141592 * 2^24) < pi * 2^24
def TWO_PI_HI_N : Nat := 105414369  -- ceil(6.283186 * 2^24) > 2 * pi * 2^24
def U_TH0_N : Nat := 4764417        -- floor(2^24 * 10^8 / 352135697)

def cdiv (a b : Nat) : Nat := (a + b - 1) / b

def p8Lo (u : Nat) : Nat :=
  let u2 := (u * u) / SCALE
  let p0 := 2 * u
  let u3 := (u * u2) / SCALE
  let p1 := u3 / 3
  let u5 := (u3 * u2) / SCALE
  let p2 := (3 * u5) / 20
  let u7 := (u5 * u2) / SCALE
  let p3 := (5 * u7) / 56
  let u9 := (u7 * u2) / SCALE
  let p4 := (35 * u9) / 576
  let u11 := (u9 * u2) / SCALE
  let p5 := (63 * u11) / 1408
  let u13 := (u11 * u2) / SCALE
  let p6 := (231 * u13) / 6656
  let u15 := (u13 * u2) / SCALE
  let p7 := (143 * u15) / 5120
  p0 + p1 + p2 + p3 + p4 + p5 + p6 + p7

def p8Hi (v : Nat) : Nat :=
  let v2 := cdiv (v * v) SCALE
  let p0 := 2 * v
  let v3 := cdiv (v * v2) SCALE
  let p1 := cdiv v3 3
  let v5 := cdiv (v3 * v2) SCALE
  let p2 := cdiv (3 * v5) 20
  let v7 := cdiv (v5 * v2) SCALE
  let p3 := cdiv (5 * v7) 56
  let v9 := cdiv (v7 * v2) SCALE
  let p4 := cdiv (35 * v9) 576
  let v11 := cdiv (v9 * v2) SCALE
  let p5 := cdiv (63 * v11) 1408
  let v13 := cdiv (v11 * v2) SCALE
  let p6 := cdiv (231 * v13) 6656
  let v15 := cdiv (v13 * v2) SCALE
  let p7 := cdiv (143 * v15) 5120
  let v17 := cdiv (v15 * v2) SCALE
  let p8 := cdiv v17 20
  p0 + p1 + p2 + p3 + p4 + p5 + p6 + p7 + p8

def TH0_LO_N : Nat := p8Lo U_TH0_N

/-! ### Soundness of `p8Lo`, `p8Hi`, `PI_LO_N`, `TWO_PI_HI_N`, `TH0_LO_N` -/

private lemma nat_div_le_real_div (a b : Nat) (hb : 0 < b) :
    ((a / b : Nat) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hb)]
  exact_mod_cast Nat.div_mul_le_self a b

private lemma real_div_le_cdiv (a b : Nat) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((cdiv a b : Nat) : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hb)]
  unfold cdiv
  have hdm := Nat.div_add_mod (a + b - 1) b
  have hml := Nat.mod_lt (a + b - 1) hb
  have h1 : a ≤ ((a + b - 1) / b) * b := by
    rw [Nat.mul_comm]
    omega
  exact_mod_cast h1

private lemma nat_pow_step_lo (a b : Nat) (x y : ℝ)
    (ha : (a : ℝ) / SCALE ≤ x) (hb : (b : ℝ) / SCALE ≤ y) (hx : 0 ≤ x) :
    (((a * b) / SCALE : Nat) : ℝ) / SCALE ≤ x * y := by
  have hS : (0 : ℝ) < SCALE := by unfold SCALE; norm_num
  have h1 : (((a * b) / SCALE : Nat) : ℝ) ≤ ((a * b : Nat) : ℝ) / SCALE :=
    nat_div_le_real_div (a * b) SCALE (by unfold SCALE; omega)
  have h2 : (((a * b) / SCALE : Nat) : ℝ) / SCALE ≤ ((a : ℝ) / SCALE) * ((b : ℝ) / SCALE) := by
    rw [div_le_iff₀ hS]
    calc (((a * b) / SCALE : Nat) : ℝ)
        ≤ ((a * b : Nat) : ℝ) / SCALE := h1
      _ = ((a : ℝ) / SCALE) * ((b : ℝ) / SCALE) * SCALE := by push_cast; field_simp [hS.ne']
  have h3 : ((a : ℝ) / SCALE) * ((b : ℝ) / SCALE) ≤ x * y :=
    mul_le_mul ha hb (by positivity) hx
  linarith

private lemma nat_pow_step_hi (a b : Nat) (x y : ℝ)
    (ha : x ≤ (a : ℝ) / SCALE) (hb : y ≤ (b : ℝ) / SCALE) (_hx : 0 ≤ x) (hy : 0 ≤ y) :
    x * y ≤ ((cdiv (a * b) SCALE : Nat) : ℝ) / SCALE := by
  have hS : (0 : ℝ) < SCALE := by unfold SCALE; norm_num
  have h1 : ((a * b : Nat) : ℝ) / SCALE ≤ ((cdiv (a * b) SCALE : Nat) : ℝ) :=
    real_div_le_cdiv (a * b) SCALE (by unfold SCALE; omega)
  have h2 : ((a : ℝ) / SCALE) * ((b : ℝ) / SCALE) ≤ ((cdiv (a * b) SCALE : Nat) : ℝ) / SCALE := by
    rw [le_div_iff₀ hS]
    calc ((a : ℝ) / SCALE) * ((b : ℝ) / SCALE) * SCALE
        = ((a * b : Nat) : ℝ) / SCALE := by push_cast; field_simp [hS.ne']
      _ ≤ ((cdiv (a * b) SCALE : Nat) : ℝ) := h1
  have h3 : x * y ≤ ((a : ℝ) / SCALE) * ((b : ℝ) / SCALE) :=
    mul_le_mul ha hb hy (by positivity)
  linarith

private lemma nat_term_lo (k m n : Nat) (x : ℝ) (hn : 0 < n) (hx : (m : ℝ) / SCALE ≤ x) :
    (((k * m) / n : Nat) : ℝ) / SCALE ≤ (k : ℝ) * x / (n : ℝ) := by
  have hS : (0 : ℝ) < SCALE := by unfold SCALE; norm_num
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 : (((k * m) / n : Nat) : ℝ) ≤ ((k * m : Nat) : ℝ) / n :=
    nat_div_le_real_div (k * m) n hn
  have h2 : (((k * m) / n : Nat) : ℝ) / SCALE ≤ (k : ℝ) * ((m : ℝ) / SCALE) / n := by
    have : ((k * m : Nat) : ℝ) / n / SCALE = (k : ℝ) * ((m : ℝ) / SCALE) / n := by
      push_cast; ring
    rw [← this]
    exact div_le_div_of_nonneg_right h1 hS.le
  have h3 : (k : ℝ) * ((m : ℝ) / SCALE) / n ≤ (k : ℝ) * x / n := by
    apply div_le_div_of_nonneg_right _ hnR.le
    exact mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg k)
  linarith

private lemma nat_term_hi (k m n : Nat) (x : ℝ) (hn : 0 < n) (hx : x ≤ (m : ℝ) / SCALE) :
    (k : ℝ) * x / (n : ℝ) ≤ ((cdiv (k * m) n : Nat) : ℝ) / SCALE := by
  have hS : (0 : ℝ) < SCALE := by unfold SCALE; norm_num
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 : ((k * m : Nat) : ℝ) / n ≤ ((cdiv (k * m) n : Nat) : ℝ) :=
    real_div_le_cdiv (k * m) n hn
  have h2 : (k : ℝ) * ((m : ℝ) / SCALE) / n ≤ ((cdiv (k * m) n : Nat) : ℝ) / SCALE := by
    have : (k : ℝ) * ((m : ℝ) / SCALE) / n = ((k * m : Nat) : ℝ) / n / SCALE := by
      push_cast; ring
    rw [this]
    exact div_le_div_of_nonneg_right h1 hS.le
  have h3 : (k : ℝ) * x / n ≤ (k : ℝ) * ((m : ℝ) / SCALE) / n := by
    apply div_le_div_of_nonneg_right _ hnR.le
    exact mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg k)
  linarith

lemma p8Lo_le_P8 (u : Nat) : ((p8Lo u : Nat) : ℝ) / SCALE ≤ P8 ((u : ℝ) / SCALE) := by
  set x : ℝ := (u : ℝ) / SCALE
  have hx : 0 ≤ x := by positivity
  set u2 := (u * u) / SCALE
  set u3 := (u * u2) / SCALE
  set u5 := (u3 * u2) / SCALE
  set u7 := (u5 * u2) / SCALE
  set u9 := (u7 * u2) / SCALE
  set u11 := (u9 * u2) / SCALE
  set u13 := (u11 * u2) / SCALE
  set u15 := (u13 * u2) / SCALE
  have hu2 : (u2 : ℝ) / SCALE ≤ x ^ 2 := by
    simpa [pow_two] using nat_pow_step_lo u u x x le_rfl le_rfl hx
  have hu3 : (u3 : ℝ) / SCALE ≤ x ^ 3 := by
    simpa [pow_succ, mul_comm] using nat_pow_step_lo u u2 x (x ^ 2) le_rfl hu2 hx
  have hu5 : (u5 : ℝ) / SCALE ≤ x ^ 5 := by
    have h := nat_pow_step_lo u3 u2 (x ^ 3) (x ^ 2) hu3 hu2 (by positivity)
    linarith [show x ^ 3 * x ^ 2 = x ^ 5 by ring]
  have hu7 : (u7 : ℝ) / SCALE ≤ x ^ 7 := by
    have h := nat_pow_step_lo u5 u2 (x ^ 5) (x ^ 2) hu5 hu2 (by positivity)
    linarith [show x ^ 5 * x ^ 2 = x ^ 7 by ring]
  have hu9 : (u9 : ℝ) / SCALE ≤ x ^ 9 := by
    have h := nat_pow_step_lo u7 u2 (x ^ 7) (x ^ 2) hu7 hu2 (by positivity)
    linarith [show x ^ 7 * x ^ 2 = x ^ 9 by ring]
  have hu11 : (u11 : ℝ) / SCALE ≤ x ^ 11 := by
    have h := nat_pow_step_lo u9 u2 (x ^ 9) (x ^ 2) hu9 hu2 (by positivity)
    linarith [show x ^ 9 * x ^ 2 = x ^ 11 by ring]
  have hu13 : (u13 : ℝ) / SCALE ≤ x ^ 13 := by
    have h := nat_pow_step_lo u11 u2 (x ^ 11) (x ^ 2) hu11 hu2 (by positivity)
    linarith [show x ^ 11 * x ^ 2 = x ^ 13 by ring]
  have hu15 : (u15 : ℝ) / SCALE ≤ x ^ 15 := by
    have h := nat_pow_step_lo u13 u2 (x ^ 13) (x ^ 2) hu13 hu2 (by positivity)
    linarith [show x ^ 13 * x ^ 2 = x ^ 15 by ring]
  have hp0 : ((2 * u : Nat) : ℝ) / SCALE = 2 * x := by push_cast; ring
  have hp1 : ((u3 / 3 : Nat) : ℝ) / SCALE ≤ x ^ 3 / 3 := by
    simpa using nat_term_lo 1 u3 3 (x ^ 3) (by omega) hu3
  have hp2 : (((3 * u5) / 20 : Nat) : ℝ) / SCALE ≤ 3 * x ^ 5 / 20 := by
    simpa using nat_term_lo 3 u5 20 (x ^ 5) (by omega) hu5
  have hp3 : (((5 * u7) / 56 : Nat) : ℝ) / SCALE ≤ 5 * x ^ 7 / 56 := by
    simpa using nat_term_lo 5 u7 56 (x ^ 7) (by omega) hu7
  have hp4 : (((35 * u9) / 576 : Nat) : ℝ) / SCALE ≤ 35 * x ^ 9 / 576 := by
    simpa using nat_term_lo 35 u9 576 (x ^ 9) (by omega) hu9
  have hp5 : (((63 * u11) / 1408 : Nat) : ℝ) / SCALE ≤ 63 * x ^ 11 / 1408 := by
    simpa using nat_term_lo 63 u11 1408 (x ^ 11) (by omega) hu11
  have hp6 : (((231 * u13) / 6656 : Nat) : ℝ) / SCALE ≤ 231 * x ^ 13 / 6656 := by
    simpa using nat_term_lo 231 u13 6656 (x ^ 13) (by omega) hu13
  have hp7 : (((143 * u15) / 5120 : Nat) : ℝ) / SCALE ≤ 143 * x ^ 15 / 5120 := by
    simpa using nat_term_lo 143 u15 5120 (x ^ 15) (by omega) hu15
  unfold p8Lo P8
  simp only [Nat.cast_add, add_div]
  linarith

lemma P8_plus_le_p8Hi (v : Nat) :
    P8 ((v : ℝ) / SCALE) + ((v : ℝ) / SCALE) ^ 17 / 20 ≤ ((p8Hi v : Nat) : ℝ) / SCALE := by
  set x : ℝ := (v : ℝ) / SCALE
  have hx : 0 ≤ x := by positivity
  set v2 := cdiv (v * v) SCALE
  set v3 := cdiv (v * v2) SCALE
  set v5 := cdiv (v3 * v2) SCALE
  set v7 := cdiv (v5 * v2) SCALE
  set v9 := cdiv (v7 * v2) SCALE
  set v11 := cdiv (v9 * v2) SCALE
  set v13 := cdiv (v11 * v2) SCALE
  set v15 := cdiv (v13 * v2) SCALE
  set v17 := cdiv (v15 * v2) SCALE
  have hv2 : x ^ 2 ≤ (v2 : ℝ) / SCALE := by
    simpa [pow_two] using nat_pow_step_hi v v x x le_rfl le_rfl hx hx
  have hv3 : x ^ 3 ≤ (v3 : ℝ) / SCALE := by
    simpa [pow_succ, mul_comm] using nat_pow_step_hi v v2 x (x ^ 2) le_rfl hv2 hx (by positivity)
  have hv5 : x ^ 5 ≤ (v5 : ℝ) / SCALE := by
    have h := nat_pow_step_hi v3 v2 (x ^ 3) (x ^ 2) hv3 hv2 (by positivity) (by positivity)
    linarith [show x ^ 3 * x ^ 2 = x ^ 5 by ring]
  have hv7 : x ^ 7 ≤ (v7 : ℝ) / SCALE := by
    have h := nat_pow_step_hi v5 v2 (x ^ 5) (x ^ 2) hv5 hv2 (by positivity) (by positivity)
    linarith [show x ^ 5 * x ^ 2 = x ^ 7 by ring]
  have hv9 : x ^ 9 ≤ (v9 : ℝ) / SCALE := by
    have h := nat_pow_step_hi v7 v2 (x ^ 7) (x ^ 2) hv7 hv2 (by positivity) (by positivity)
    linarith [show x ^ 7 * x ^ 2 = x ^ 9 by ring]
  have hv11 : x ^ 11 ≤ (v11 : ℝ) / SCALE := by
    have h := nat_pow_step_hi v9 v2 (x ^ 9) (x ^ 2) hv9 hv2 (by positivity) (by positivity)
    linarith [show x ^ 9 * x ^ 2 = x ^ 11 by ring]
  have hv13 : x ^ 13 ≤ (v13 : ℝ) / SCALE := by
    have h := nat_pow_step_hi v11 v2 (x ^ 11) (x ^ 2) hv11 hv2 (by positivity) (by positivity)
    linarith [show x ^ 11 * x ^ 2 = x ^ 13 by ring]
  have hv15 : x ^ 15 ≤ (v15 : ℝ) / SCALE := by
    have h := nat_pow_step_hi v13 v2 (x ^ 13) (x ^ 2) hv13 hv2 (by positivity) (by positivity)
    linarith [show x ^ 13 * x ^ 2 = x ^ 15 by ring]
  have hv17 : x ^ 17 ≤ (v17 : ℝ) / SCALE := by
    have h := nat_pow_step_hi v15 v2 (x ^ 15) (x ^ 2) hv15 hv2 (by positivity) (by positivity)
    linarith [show x ^ 15 * x ^ 2 = x ^ 17 by ring]
  have hp0 : 2 * x = ((2 * v : Nat) : ℝ) / SCALE := by push_cast; ring
  have hp1 : x ^ 3 / 3 ≤ ((cdiv v3 3 : Nat) : ℝ) / SCALE := by
    simpa using nat_term_hi 1 v3 3 (x ^ 3) (by omega) hv3
  have hp2 : 3 * x ^ 5 / 20 ≤ ((cdiv (3 * v5) 20 : Nat) : ℝ) / SCALE := by
    simpa using nat_term_hi 3 v5 20 (x ^ 5) (by omega) hv5
  have hp3 : 5 * x ^ 7 / 56 ≤ ((cdiv (5 * v7) 56 : Nat) : ℝ) / SCALE := by
    simpa using nat_term_hi 5 v7 56 (x ^ 7) (by omega) hv7
  have hp4 : 35 * x ^ 9 / 576 ≤ ((cdiv (35 * v9) 576 : Nat) : ℝ) / SCALE := by
    simpa using nat_term_hi 35 v9 576 (x ^ 9) (by omega) hv9
  have hp5 : 63 * x ^ 11 / 1408 ≤ ((cdiv (63 * v11) 1408 : Nat) : ℝ) / SCALE := by
    simpa using nat_term_hi 63 v11 1408 (x ^ 11) (by omega) hv11
  have hp6 : 231 * x ^ 13 / 6656 ≤ ((cdiv (231 * v13) 6656 : Nat) : ℝ) / SCALE := by
    simpa using nat_term_hi 231 v13 6656 (x ^ 13) (by omega) hv13
  have hp7 : 143 * x ^ 15 / 5120 ≤ ((cdiv (143 * v15) 5120 : Nat) : ℝ) / SCALE := by
    simpa using nat_term_hi 143 v15 5120 (x ^ 15) (by omega) hv15
  have hp8 : x ^ 17 / 20 ≤ ((cdiv v17 20 : Nat) : ℝ) / SCALE := by
    simpa using nat_term_hi 1 v17 20 (x ^ 17) (by omega) hv17
  unfold p8Hi P8
  simp only [Nat.cast_add, add_div]
  linarith

lemma pi_lo_lt_pi : (PI_LO_N : ℝ) / SCALE < Real.pi := by
  have h := Real.pi_gt_d6
  unfold PI_LO_N SCALE
  linarith

lemma two_pi_lt_two_pi_hi : 2 * Real.pi < (TWO_PI_HI_N : ℝ) / SCALE := by
  have h := Real.pi_lt_d6
  unfold TWO_PI_HI_N SCALE
  linarith

lemma th0_lo_le_th0 : (TH0_LO_N : ℝ) / SCALE ≤ th0 := by
  unfold TH0_LO_N th0
  have hr : r15 < (R15_HI_N : ℝ) / R15_SCALE := by
    unfold R15_HI_N R15_SCALE; exact r15_lt
  have hr_sq_pos : 0 < r15 ^ 2 := sq_pos_of_pos r15_pos
  have hx1 : -1 ≤ 1 - 2 / r15 ^ 2 := by
    have : 2 / r15 ^ 2 < 1 := by
      rw [div_lt_one hr_sq_pos]; nlinarith [r15_gt]
    linarith
  have hx2 : 1 - 2 / r15 ^ 2 ≤ 1 := by
    have : 0 ≤ 2 / r15 ^ 2 := div_nonneg (by norm_num) hr_sq_pos.le
    linarith
  have hu_le : ((U_TH0_N : ℝ) / SCALE) ≤ 1 / r15 := by
    have h1 : (U_TH0_N : ℝ) / SCALE ≤ (R15_SCALE : ℝ) / R15_HI_N := by
      unfold U_TH0_N SCALE R15_SCALE R15_HI_N; norm_num
    have hRS : (0 : ℝ) < R15_SCALE := by unfold R15_SCALE; norm_num
    have hRH : (0 : ℝ) < R15_HI_N := by unfold R15_HI_N; norm_num
    have h2 : (R15_SCALE : ℝ) / R15_HI_N < 1 / r15 := by
      rw [div_lt_div_iff₀ hRH r15_pos]
      have hmul : r15 * (R15_SCALE : ℝ) < R15_HI_N := (lt_div_iff₀ hRS).mp hr
      linarith
    linarith
  have hu_sq : ((U_TH0_N : ℝ) / SCALE) ^ 2 ≤ (1 - (1 - 2 / r15 ^ 2)) / 2 := by
    have hsimp : (1 - (1 - 2 / r15 ^ 2)) / 2 = (1 / r15) ^ 2 := by ring
    rw [hsimp]
    nlinarith [show (0 : ℝ) ≤ (U_TH0_N : ℝ) / SCALE by positivity]
  exact (p8Lo_le_P8 U_TH0_N).trans (P8_le_arccos hx1 hx2 (by positivity) hu_sq)

/-! ### Hint-checked pure-`Nat` lower bounds for `Theta(a, b)` and `psi(a)` at exact grid points -/

def checkThetaPosCorner (a b u : Nat) : Bool :=
  let d := if a ≥ b then a - b else b - a
  if d ≥ 2 * QR then u == 0
  else if a + b ≤ 2 * QR then u ≤ SCALE
  else 4 * a * b * u * u ≤ (4 * QR * QR - d * d) * SCALE * SCALE

def checkThetaNegCorner (a b v : Nat) : Bool :=
  if a + b ≤ 2 * QR then true
  else
    let apb := a + b
    (apb * apb - 4 * QR * QR) * SCALE * SCALE ≤ 4 * a * b * v * v

def checkPsiHint (a u : Nat) : Bool :=
  if R15_HI_N * QR ≤ a * R15_SCALE then false
  else
    let d := R15_HI_N * QR - a * R15_SCALE
    if d ≥ 2 * QR * R15_SCALE then u == 0
    else
      4 * a * R15_HI_N * QR * R15_SCALE * u * u ≤
      (4 * (QR * R15_SCALE) * (QR * R15_SCALE) - d * d) * SCALE * SCALE

lemma checkThetaPosCorner_sound {a b u : Nat} (ha : 0 < a) (hb : 0 < b)
    (hok : checkThetaPosCorner a b u = true) :
    ((p8Lo u : Nat) : ℝ) / SCALE ≤ Theta ((a : ℝ) / QR) ((b : ℝ) / QR) := by
  unfold checkThetaPosCorner at hok
  set d := if a ≥ b then a - b else b - a
  have hQR : (0 : ℝ) < QR := by unfold QR; norm_num
  have hS : (0 : ℝ) < SCALE := by unfold SCALE; norm_num
  have haR : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hd_sq : (d : ℝ) ^ 2 = ((a : ℝ) - (b : ℝ)) ^ 2 := by
    by_cases hge : a ≥ b
    · simp only [d, hge, ↓reduceIte, Nat.cast_sub hge]
    · simp only [d, hge, ↓reduceIte]
      have hle : a ≤ b := by omega
      rw [Nat.cast_sub hle]; ring
  by_cases hd2 : d ≥ 2 * QR
  · simp only [hd2, ↓reduceIte, beq_iff_eq] at hok
    subst hok
    have hp0 : p8Lo 0 = 0 := rfl
    rw [hp0]; simp only [Nat.cast_zero, zero_div]
    exact Real.arccos_nonneg _
  · simp only [hd2, ↓reduceIte] at hok
    by_cases hab : a + b ≤ 2 * QR
    · simp only [hab, ↓reduceIte, decide_eq_true_eq] at hok
      have hcos_le : cosTheta ((a : ℝ) / QR) ((b : ℝ) / QR) ≤ -1 := by
        unfold cosTheta
        have hsum : (a : ℝ) + (b : ℝ) ≤ 2 * QR := by exact_mod_cast hab
        have hnum : ((a : ℝ) / QR) ^ 2 + ((b : ℝ) / QR) ^ 2 - 4 ≤ - (2 * ((a : ℝ) / QR) * ((b : ℝ) / QR)) := by
          have hab_nn : 0 ≤ ((a : ℝ) + b) / QR := by positivity
          have : (((a : ℝ) + b) / QR) ^ 2 ≤ 4 := by
            have : ((a : ℝ) + b) / QR ≤ 2 := by rw [div_le_iff₀ hQR]; linarith
            nlinarith
          nlinarith [show ((a : ℝ) / QR) ^ 2 + ((b : ℝ) / QR) ^ 2 + 2 * ((a : ℝ) / QR) * ((b : ℝ) / QR) =
            (((a : ℝ) + b) / QR) ^ 2 by ring]
        rw [div_le_iff₀ (by positivity)]
        linarith
      have hth_pi : Theta ((a : ℝ) / QR) ((b : ℝ) / QR) = Real.pi := by
        unfold Theta
        have hmin : min 1 (cosTheta ((a : ℝ) / QR) ((b : ℝ) / QR)) ≤ -1 :=
          (min_le_right _ _).trans hcos_le
        rw [max_eq_left hmin, Real.arccos_neg_one]
      rw [hth_pi]
      have hu1 : (u : ℝ) / SCALE ≤ 1 := by
        rw [div_le_one hS]; exact_mod_cast hok
      calc ((p8Lo u : Nat) : ℝ) / SCALE ≤ P8 ((u : ℝ) / SCALE) := p8Lo_le_P8 u
        _ ≤ 2 * Real.arcsin ((u : ℝ) / SCALE) := P8_le_two_arcsin (by positivity) hu1
        _ ≤ 2 * Real.arcsin 1 := by linarith [Real.arcsin_le_arcsin hu1]
        _ = Real.pi := by rw [Real.arcsin_one]; ring
    · simp only [hab, ↓reduceIte, decide_eq_true_eq] at hok
      have hcos_gt : -1 < cosTheta ((a : ℝ) / QR) ((b : ℝ) / QR) := by
        unfold cosTheta
        have hsum : (2 * QR : ℝ) < (a : ℝ) + b := by exact_mod_cast (show 2 * QR < a + b by omega)
        have hpos_sum : 4 < (((a : ℝ) + b) / QR) ^ 2 := by
          have : 2 < ((a : ℝ) + b) / QR := by rw [lt_div_iff₀ hQR]; linarith
          nlinarith
        rw [lt_div_iff₀ (by positivity)]
        nlinarith [show ((a : ℝ) / QR) ^ 2 + ((b : ℝ) / QR) ^ 2 + 2 * ((a : ℝ) / QR) * ((b : ℝ) / QR) =
          (((a : ℝ) + b) / QR) ^ 2 by ring]
      have hcos_lt : cosTheta ((a : ℝ) / QR) ((b : ℝ) / QR) < 1 := by
        unfold cosTheta
        have hdiff : (d : ℝ) < 2 * QR := by exact_mod_cast (show d < 2 * QR by omega)
        have hlt_sq : (((a : ℝ) - b) / QR) ^ 2 < 4 := by
          have : (d : ℝ) ^ 2 < (2 * QR : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
          rw [hd_sq] at this
          rw [div_pow, div_lt_iff₀ (by positivity)]
          nlinarith
        rw [div_lt_iff₀ (by positivity)]
        nlinarith [show ((a : ℝ) / QR) ^ 2 + ((b : ℝ) / QR) ^ 2 - 2 * ((a : ℝ) / QR) * ((b : ℝ) / QR) =
          (((a : ℝ) - b) / QR) ^ 2 by ring]
      have hclamp : max (-1) (min 1 (cosTheta ((a : ℝ) / QR) ((b : ℝ) / QR))) =
          cosTheta ((a : ℝ) / QR) ((b : ℝ) / QR) := by
        rw [min_eq_right hcos_lt.le, max_eq_right hcos_gt.le]
      unfold Theta
      rw [hclamp]
      have hnat_ineq : 4 * (a : ℝ) * b * (u : ℝ) ^ 2 ≤ (4 * (QR : ℝ) ^ 2 - (d : ℝ) ^ 2) * (SCALE : ℝ) ^ 2 := by
        have hle_dd : d * d ≤ 4 * QR * QR := by nlinarith
        have hcast : ((4 * a * b * u * u : Nat) : ℝ) ≤
            (((4 * QR * QR - d * d) * SCALE * SCALE : Nat) : ℝ) := by exact_mod_cast hok
        push_cast [Nat.cast_sub hle_dd] at hcast
        linarith
      rw [hd_sq] at hnat_ineq
      have hu_sq : ((u : ℝ) / SCALE) ^ 2 ≤ (1 - cosTheta ((a : ℝ) / QR) ((b : ℝ) / QR)) / 2 := by
        unfold cosTheta
        have hident : (1 - (((a : ℝ) / QR) ^ 2 + ((b : ℝ) / QR) ^ 2 - 4) / (2 * ((a : ℝ) / QR) * ((b : ℝ) / QR))) / 2 =
            (4 * (QR : ℝ) ^ 2 - ((a : ℝ) - b) ^ 2) / (4 * (a : ℝ) * b) := by
          field_simp [hQR.ne', haR.ne', hbR.ne']; ring
        rw [hident, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      exact (p8Lo_le_P8 u).trans (P8_le_arccos hcos_gt.le hcos_lt.le (by positivity) hu_sq)

lemma checkThetaNegCorner_sound {a b v : Nat} (ha : 0 < a) (hb : 0 < b)
    (hv_half : 2 * v * v ≤ SCALE * SCALE)
    (hok : checkThetaNegCorner a b v = true) :
    ((PI_LO_N - p8Hi v : Nat) : ℝ) / SCALE ≤ Theta ((a : ℝ) / QR) ((b : ℝ) / QR) := by
  have hQR : (0 : ℝ) < QR := by unfold QR; norm_num
  have hS : (0 : ℝ) < SCALE := by unfold SCALE; norm_num
  have haR : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hv_halfR : ((v : ℝ) / SCALE) ^ 2 ≤ 1 / 2 := by
    have h1 : (2 * v * v : Nat) ≤ SCALE * SCALE := hv_half
    have h2 : (2 : ℝ) * v * v ≤ (SCALE : ℝ) * SCALE := by exact_mod_cast h1
    rw [div_pow, div_le_iff₀ (by positivity)]
    nlinarith
  by_cases hsub0 : PI_LO_N ≤ p8Hi v
  · rw [Nat.sub_eq_zero_of_le hsub0]; simp only [Nat.cast_zero, zero_div]
    exact Real.arccos_nonneg _
  · have hlt : p8Hi v < PI_LO_N := by omega
    have hnat_sub : ((PI_LO_N - p8Hi v : Nat) : ℝ) / SCALE =
        (PI_LO_N : ℝ) / SCALE - (p8Hi v : ℝ) / SCALE := by
      rw [Nat.cast_sub hlt.le, sub_div]
    rw [hnat_sub]
    clear hsub0 hlt hnat_sub
    unfold checkThetaNegCorner at hok
    by_cases hab : a + b ≤ 2 * QR
    · have hcos_le : cosTheta ((a : ℝ) / QR) ((b : ℝ) / QR) ≤ -1 := by
        unfold cosTheta
        have hsum : (a : ℝ) + b ≤ 2 * QR := by exact_mod_cast hab
        have hab_nn : 0 ≤ ((a : ℝ) + b) / QR := by positivity
        have : (((a : ℝ) + b) / QR) ^ 2 ≤ 4 := by
          have : ((a : ℝ) + b) / QR ≤ 2 := by rw [div_le_iff₀ hQR]; linarith
          nlinarith
        rw [div_le_iff₀ (by positivity)]
        nlinarith [show ((a : ℝ) / QR) ^ 2 + ((b : ℝ) / QR) ^ 2 + 2 * ((a : ℝ) / QR) * ((b : ℝ) / QR) =
          (((a : ℝ) + b) / QR) ^ 2 by ring]
      have hth_pi : Theta ((a : ℝ) / QR) ((b : ℝ) / QR) = Real.pi := by
        unfold Theta
        rw [max_eq_left ((min_le_right _ _).trans hcos_le), Real.arccos_neg_one]
      rw [hth_pi]
      linarith [pi_lo_lt_pi, show (0 : ℝ) ≤ (p8Hi v : ℝ) / SCALE by positivity]
    · simp only [hab, ↓reduceIte, decide_eq_true_eq] at hok
      have h2qr_le : 2 * QR ≤ a + b := by omega
      have hge4 : 4 * QR * QR ≤ (a + b) * (a + b) := by
        calc 4 * QR * QR = (2 * QR) * (2 * QR) := by ring
          _ ≤ (a + b) * (a + b) := Nat.mul_le_mul h2qr_le h2qr_le
      have hnat_ineq : (((a : ℝ) + b) ^ 2 - 4 * (QR : ℝ) ^ 2) * (SCALE : ℝ) ^ 2 ≤
          4 * (a : ℝ) * b * (v : ℝ) ^ 2 := by
        have hcast : ((((a + b) * (a + b) - 4 * QR * QR) * SCALE * SCALE : Nat) : ℝ) ≤
            ((4 * a * b * v * v : Nat) : ℝ) := by exact_mod_cast hok
        push_cast [Nat.cast_sub hge4] at hcast
        linarith
      have hcos_gt : -1 < cosTheta ((a : ℝ) / QR) ((b : ℝ) / QR) := by
        unfold cosTheta
        have hsum : (2 * QR : ℝ) < (a : ℝ) + b := by exact_mod_cast (show 2 * QR < a + b by omega)
        have h2lt : 2 < ((a : ℝ) + b) / QR := by rw [lt_div_iff₀ hQR]; linarith
        have hsq4 : 4 < (((a : ℝ) + b) / QR) ^ 2 := by
          calc (4 : ℝ) = 2 * 2 := by norm_num
            _ < (((a : ℝ) + b) / QR) * (((a : ℝ) + b) / QR) :=
                mul_lt_mul' h2lt.le h2lt (by norm_num) (by linarith)
            _ = (((a : ℝ) + b) / QR) ^ 2 := by ring
        rw [lt_div_iff₀ (by positivity)]
        have hid : ((a : ℝ) / QR) ^ 2 + ((b : ℝ) / QR) ^ 2 + 2 * ((a : ℝ) / QR) * ((b : ℝ) / QR) =
            (((a : ℝ) + b) / QR) ^ 2 := by ring
        linarith
      have hv_sq : (1 + cosTheta ((a : ℝ) / QR) ((b : ℝ) / QR)) / 2 ≤ ((v : ℝ) / SCALE) ^ 2 := by
        unfold cosTheta
        have hident : (1 + (((a : ℝ) / QR) ^ 2 + ((b : ℝ) / QR) ^ 2 - 4) / (2 * ((a : ℝ) / QR) * ((b : ℝ) / QR))) / 2 =
            (((a : ℝ) + b) ^ 2 - 4 * (QR : ℝ) ^ 2) / (4 * (a : ℝ) * b) := by
          field_simp [hQR.ne', haR.ne', hbR.ne']; ring
        rw [hident, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      have hcos_le0 : cosTheta ((a : ℝ) / QR) ((b : ℝ) / QR) ≤ 0 := by linarith
      have hclamp : max (-1) (min 1 (cosTheta ((a : ℝ) / QR) ((b : ℝ) / QR))) =
          cosTheta ((a : ℝ) / QR) ((b : ℝ) / QR) := by
        rw [min_eq_right (by linarith), max_eq_right hcos_gt.le]
      unfold Theta
      rw [hclamp]
      have harc := pi_sub_P8_plus_le_arccos hcos_gt.le (by linarith) (by positivity) hv_halfR hv_sq
      have hp := P8_plus_le_p8Hi v
      linarith [pi_lo_lt_pi]

lemma checkPsiHint_sound {a u : Nat} (ha : 0 < a) (hok : checkPsiHint a u = true) :
    ((p8Lo u : Nat) : ℝ) / SCALE ≤ psi ((a : ℝ) / QR) := by
  unfold checkPsiHint at hok
  have hQR : (0 : ℝ) < QR := by unfold QR; norm_num
  have hRS : (0 : ℝ) < R15_SCALE := by unfold R15_SCALE; norm_num
  have hRH : (0 : ℝ) < R15_HI_N := by unfold R15_HI_N; norm_num
  have hS : (0 : ℝ) < SCALE := by unfold SCALE; norm_num
  have haR : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  by_cases hbig : R15_HI_N * QR ≤ a * R15_SCALE
  · simp [hbig] at hok
  · simp only [hbig, ↓reduceIte] at hok
    set d := R15_HI_N * QR - a * R15_SCALE
    by_cases hd2 : d ≥ 2 * QR * R15_SCALE
    · simp only [hd2, ↓reduceIte, beq_iff_eq] at hok
      subst hok
      have hp0 : p8Lo 0 = 0 := rfl
      rw [hp0]; simp only [Nat.cast_zero, zero_div]
      exact Real.arccos_nonneg _
    · simp only [hd2, ↓reduceIte, decide_eq_true_eq] at hok
      set ar : ℝ := (a : ℝ) / QR
      set rr : ℝ := (R15_HI_N : ℝ) / R15_SCALE
      have hrr_gt : r15 < rr := by unfold rr R15_HI_N R15_SCALE; exact r15_lt
      have har_pos : 0 < ar := by positivity
      have har_lt_rr : ar < rr := by
        unfold ar rr
        rw [div_lt_div_iff₀ hQR hRS]
        exact_mod_cast (show a * R15_SCALE < R15_HI_N * QR by omega)
      have hd_eq : (d : ℝ) = ((R15_HI_N : ℝ) * QR - (a : ℝ) * R15_SCALE) := by
        have hle : a * R15_SCALE ≤ R15_HI_N * QR := by omega
        dsimp [d]; rw [Nat.cast_sub hle]; push_cast; ring
      have hdiff_lt2 : rr - ar < 2 := by
        have hd_lt : (d : ℝ) < 2 * QR * R15_SCALE := by
          exact_mod_cast (show d < 2 * QR * R15_SCALE by omega)
        unfold rr ar
        rw [div_sub_div _ _ hRS.ne' hQR.ne', div_lt_iff₀ (by positivity)]
        linarith
      -- Show cosPsi ar ≤ (ar^2 + rr^2 - 4) / (2 * ar * rr) < 1!
      have hden1_pos : 0 < 2 * ar * r15 := mul_pos (mul_pos (by norm_num) har_pos) r15_pos
      have hden2_pos : 0 < 2 * ar * rr := by positivity
      have hcos_le : cosPsi ar ≤ (ar ^ 2 + rr ^ 2 - 4) / (2 * ar * rr) := by
        unfold cosPsi
        rw [div_le_div_iff₀ hden1_pos hden2_pos]
        have hr_diff : rr - r15 < 1 := by
          have : r15 > 3 := by linarith [r15_gt]
          have : rr < 4 := by unfold rr R15_HI_N R15_SCALE; norm_num
          linarith
        have hpos_fac : 0 ≤ r15 * rr + 4 - ar ^ 2 := by
          have har_sq : ar ^ 2 ≤ rr ^ 2 := by nlinarith
          have : rr ^ 2 - r15 * rr = rr * (rr - r15) := by ring
          have hrr_lt4 : rr < 4 := by unfold rr R15_HI_N R15_SCALE; norm_num
          nlinarith [r15_pos]
        have hid : (ar ^ 2 + rr ^ 2 - 4) * (2 * ar * r15) - (ar ^ 2 + r15 ^ 2 - 4) * (2 * ar * rr) =
            2 * ar * (rr - r15) * (r15 * rr + 4 - ar ^ 2) := by ring
        have hprod_nn : 0 ≤ 2 * ar * (rr - r15) * (r15 * rr + 4 - ar ^ 2) :=
          mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hrr_gt.le)) hpos_fac
        linarith
      have hcos_rr_lt1 : (ar ^ 2 + rr ^ 2 - 4) / (2 * ar * rr) < 1 := by
        rw [div_lt_one hden2_pos]
        have : (rr - ar) ^ 2 < 4 := by nlinarith
        nlinarith
      have hcos_gt0 : 0 < cosPsi ar := by
        unfold cosPsi
        apply div_pos _ hden1_pos
        nlinarith [r15_gt]
      have hclamp : max (-1) (min 1 (cosPsi ar)) = cosPsi ar := by
        rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      unfold psi
      rw [hclamp]
      have hle_dd : d * d ≤ 4 * (QR * R15_SCALE) * (QR * R15_SCALE) := by nlinarith
      have hnat_ineq : 4 * (a : ℝ) * R15_HI_N * QR * R15_SCALE * (u : ℝ) ^ 2 ≤
          (4 * ((QR : ℝ) * R15_SCALE) ^ 2 - (d : ℝ) ^ 2) * (SCALE : ℝ) ^ 2 := by
        have hcast : ((4 * a * R15_HI_N * QR * R15_SCALE * u * u : Nat) : ℝ) ≤
            (((4 * (QR * R15_SCALE) * (QR * R15_SCALE) - d * d) * SCALE * SCALE : Nat) : ℝ) := by
          exact_mod_cast hok
        push_cast [Nat.cast_sub hle_dd] at hcast
        linarith
      have hu_sq_rr : ((u : ℝ) / SCALE) ^ 2 ≤ (1 - (ar ^ 2 + rr ^ 2 - 4) / (2 * ar * rr)) / 2 := by
        have hident : (1 - (ar ^ 2 + rr ^ 2 - 4) / (2 * ar * rr)) / 2 =
            (4 * ((QR : ℝ) * R15_SCALE) ^ 2 - (d : ℝ) ^ 2) /
            (4 * (a : ℝ) * R15_HI_N * QR * R15_SCALE) := by
          rw [hd_eq]; unfold ar rr
          field_simp [hQR.ne', hRS.ne', haR.ne', hRH.ne']; ring
        rw [hident, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      have hu_sq : ((u : ℝ) / SCALE) ^ 2 ≤ (1 - cosPsi ar) / 2 := by linarith
      exact (p8Lo_le_P8 u).trans (P8_le_arccos (by linarith) (by linarith) (by positivity) hu_sq)

end Circles15
