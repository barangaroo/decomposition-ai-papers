import Mathlib.Analysis.InnerProductSpace.PiL2
import Solution.Basic
import Solution.JohnCone
import Solution.Spindle
import Solution.Icosahedral
import Solution.BoxCertDefs

open Set Metric
open Hadwiger4D.Icosahedral Hadwiger4D.Spindle Hadwiger4D.JohnCone

namespace Hadwiger4D
namespace BoxCert

noncomputable section

/-- Real value of the fixed-point scale `D = 10000`. -/
abbrev DR : ℝ := (D : ℝ)

lemma DR_eq : DR = 10000 := by norm_num [DR, D]
lemma DR_pos : (0 : ℝ) < DR := by rw [DR_eq]; norm_num

private lemma le_of_sq_le_sq_nn {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) :
    a ≤ b := by
  nlinarith

private lemma convex_interp_eq {a b x : ℝ} (h : a < b) :
    x = (1 - (x - a) / (b - a)) * a + ((x - a) / (b - a)) * b := by
  have hne : b - a ≠ 0 := (sub_pos.mpr h).ne'
  field_simp [hne]; ring

private lemma max_div_pos {a b c : ℝ} (hc : 0 < c) : max a b / c = max (a / c) (b / c) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h hc.le)]
  · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h hc.le)]

private lemma sq_le_max_sq {lo hi x : ℝ} (hlo : lo ≤ x) (hhi : x ≤ hi) :
    x ^ 2 ≤ max (lo ^ 2) (hi ^ 2) := by
  by_cases hx : 0 ≤ x
  · exact le_trans (by nlinarith) (le_max_right _ _)
  · exact le_trans (by nlinarith) (le_max_left _ _)

private lemma quad_monic_le_max {lo hi x A B : ℝ} (hlo : lo ≤ x) (hhi : x ≤ hi) :
    x ^ 2 - 2 * A * x + B ≤ max (lo ^ 2 - 2 * A * lo + B) (hi ^ 2 - 2 * A * hi + B) := by
  by_cases heq : lo = hi
  · subst heq; have : x = lo := le_antisymm hhi hlo; subst this; simp
  · have hpos : 0 < hi - lo := sub_pos.mpr (lt_of_le_of_ne (hlo.trans hhi) heq)
    let lam : ℝ := (x - lo) / (hi - lo)
    have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr hlo) hpos.le
    have hlam1 : lam ≤ 1 := (div_le_one hpos).mpr (by linarith)
    have hx_eq : x = (1 - lam) * lo + lam * hi := by dsimp only [lam]; field_simp [hpos.ne']; ring
    have hident :
        (1 - lam) * (lo ^ 2 - 2 * A * lo + B) + lam * (hi ^ 2 - 2 * A * hi + B) -
        (x ^ 2 - 2 * A * x + B) = lam * (1 - lam) * (hi - lo) ^ 2 := by
      rw [hx_eq]; ring
    have hgap : 0 ≤ lam * (1 - lam) * (hi - lo) ^ 2 :=
      mul_nonneg (mul_nonneg hlam0 (sub_nonneg.mpr hlam1)) (sq_nonneg _)
    have h1 := le_max_left (lo ^ 2 - 2 * A * lo + B) (hi ^ 2 - 2 * A * hi + B)
    have h2 := le_max_right (lo ^ 2 - 2 * A * lo + B) (hi ^ 2 - 2 * A * hi + B)
    nlinarith

private lemma int_imax_cast (a b : Int) : ((imax a b : Int) : ℝ) = max (a : ℝ) (b : ℝ) := by
  dsimp only [imax]; split_ifs with h
  · have hr : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast h
    rw [max_eq_right hr]
  · push Not at h
    have hr : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast h.le
    rw [max_eq_left hr]

private lemma int_iabs_cast (a : Int) : ((iabs a : Int) : ℝ) = |(a : ℝ)| := by
  dsimp only [iabs]; split_ifs with h
  · have hr : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast h
    rw [abs_of_nonneg hr]
  · push Not at h
    have hr : (a : ℝ) < 0 := by exact_mod_cast h
    rw [abs_of_neg hr, Int.cast_neg]

/-- Tangent-plane ray `w(p, q) = ex + (φ - 1) p ey + (2 - φ)(1 - p) q ez` in `ℝ³`. -/
def wRay (p q : ℝ) : R3 :=
  ex + ((phi - 1) * p) • ey + ((2 - phi) * (1 - p) * q) • ez

lemma norm_sq_wRay (p q : ℝ) :
    ‖wRay p q‖ ^ 2 = 1 + ((phi - 1) * p) ^ 2 + ((2 - phi) * (1 - p) * q) ^ 2 := by
  dsimp only [wRay]
  have h := norm_sq_basis 1 ((phi - 1) * p) ((2 - phi) * (1 - p) * q)
  simpa [one_smul] using h

lemma norm_wRay_eq (p q : ℝ) :
    ‖wRay p q‖ = Real.sqrt (1 + ((phi - 1) * p) ^ 2 + ((2 - phi) * (1 - p) * q) ^ 2) := by
  rw [← norm_sq_wRay p q, Real.sqrt_sq (norm_nonneg _)]

lemma norm_wRay_pos (p q : ℝ) : 0 < ‖wRay p q‖ := by
  rw [norm_wRay_eq]
  apply Real.sqrt_pos.mpr
  nlinarith [sq_nonneg ((phi - 1) * p), sq_nonneg ((2 - phi) * (1 - p) * q)]

lemma inner_v5Hat_wRay (p q : ℝ) :
    inner ℝ v5Hat (wRay p q) = (phi + (phi - 1) * p) / Real.sqrt (phi + 2) := by
  dsimp only [v5Hat, wRay]
  rw [v5Raw_eq]
  simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq, ex_norm, ey_norm,
    inner_ex_ey, inner_ex_ez, inner_ey_ex, inner_ey_ez]
  ring

lemma inner_v3Hat_wRay (p q : ℝ) :
    inner ℝ v3Hat (wRay p q) = (phi + (2 * phi - 3) * (1 - p) * q) / Real.sqrt 3 := by
  dsimp only [v3Hat, wRay]
  rw [v3Raw_eq]
  simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq, ex_norm, ez_norm,
    inner_ex_ey, inner_ex_ez, inner_ez_ex, inner_ez_ey]
  have hcoeff : (phi - 1) * (2 - phi) = 2 * phi - 3 := by linear_combination -phi_sq
  calc 1 / Real.sqrt 3 * (phi * 1 ^ 2 + (phi - 1) * 0) +
        (phi - 1) * p * (1 / Real.sqrt 3 * (phi * 0 + (phi - 1) * 0)) +
        (2 - phi) * (1 - p) * q * (1 / Real.sqrt 3 * (phi * 0 + (phi - 1) * 1 ^ 2))
      = (phi + ((phi - 1) * (2 - phi)) * (1 - p) * q) / Real.sqrt 3 := by ring
    _ = (phi + (2 * phi - 3) * (1 - p) * q) / Real.sqrt 3 := by rw [hcoeff]

/-- **2D Quasiconcave Lower Bound (used for the corner lower bounds of the box certificate)**. -/
lemma quasiconcave_inner_div_norm {v w₁ w₂ : R3} {t m : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hm : 0 ≤ m)
    (hw₁ : 0 < ‖w₁‖) (hw₂ : 0 < ‖w₂‖) (hw : 0 < ‖(1 - t) • w₁ + t • w₂‖)
    (h1 : m ≤ inner ℝ v w₁ / ‖w₁‖) (h2 : m ≤ inner ℝ v w₂ / ‖w₂‖) :
    m ≤ inner ℝ v ((1 - t) • w₁ + t • w₂) / ‖(1 - t) • w₁ + t • w₂‖ := by
  rw [le_div_iff₀ hw]
  have hm1 : m * ‖w₁‖ ≤ inner ℝ v w₁ := (le_div_iff₀ hw₁).mp h1
  have hm2 : m * ‖w₂‖ ≤ inner ℝ v w₂ := (le_div_iff₀ hw₂).mp h2
  have htri : ‖(1 - t) • w₁ + t • w₂‖ ≤ (1 - t) * ‖w₁‖ + t * ‖w₂‖ := by
    calc ‖(1 - t) • w₁ + t • w₂‖
        ≤ ‖(1 - t) • w₁‖ + ‖t • w₂‖ := norm_add_le _ _
      _ = (1 - t) * ‖w₁‖ + t * ‖w₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg ht0]
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  calc m * ‖(1 - t) • w₁ + t • w₂‖
      ≤ m * ((1 - t) * ‖w₁‖ + t * ‖w₂‖) := mul_le_mul_of_nonneg_left htri hm
    _ = (1 - t) * (m * ‖w₁‖) + t * (m * ‖w₂‖) := by ring
    _ ≤ (1 - t) * inner ℝ v w₁ + t * inner ℝ v w₂ := by
        have hA := mul_le_mul_of_nonneg_left hm1 (sub_nonneg.mpr ht1)
        have hB := mul_le_mul_of_nonneg_left hm2 ht0
        linarith

/-- Soundness of `checkAlphaCorner` at a single corner `(p/D, q/D)`. -/
lemma checkAlphaCorner_sound {p q aLo : Int}
    (hp0 : 0 ≤ p) (hp1 : p ≤ D) (hq0 : 0 ≤ q)
    (hok : checkAlphaCorner p q aLo = true) :
    (aLo : ℝ) / DR ≤ inner ℝ v5Hat (wRay ((p : ℝ) / DR) ((q : ℝ) / DR)) /
      ‖wRay ((p : ℝ) / DR) ((q : ℝ) / DR)‖ := by
  dsimp only [checkAlphaCorner] at hok
  by_cases ha : ilt 0 aLo = true
  · rw [if_pos ha] at hok
    simp only [ilt, ile, decide_eq_true_eq] at ha hok
    have ha_pos : (0 : ℝ) < (aLo : ℝ) := by exact_mod_cast ha
    have hp0r : (0 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp0
    have hp1r : (p : ℝ) ≤ DR := by exact_mod_cast hp1
    have hq0r : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq0
    have hD_phi_pos : (0 : ℝ) < (D_PHI : ℝ) := by norm_num [D_PHI]
    have hD_pos : (0 : ℝ) < DR := DR_pos
    have hphi_lo : (PHI_LO : ℝ) / (D_PHI : ℝ) ≤ phi := by
      have := phi_lo; norm_num [PHI_LO, D_PHI] at this ⊢; exact this
    have hphi_hi : phi ≤ (PHI_HI : ℝ) / (D_PHI : ℝ) := by
      have := phi_hi; norm_num [PHI_HI, D_PHI] at this ⊢; exact this
    have hreal : ((aLo : ℝ) * (aLo : ℝ) * ((PHI_HI : ℝ) + 2 * (D_PHI : ℝ)) *
        (((D_PHI : ℝ) * DR * DR) * ((D_PHI : ℝ) * DR * DR) +
          (((PHI_HI : ℝ) - (D_PHI : ℝ)) * (p : ℝ) * DR) *
            (((PHI_HI : ℝ) - (D_PHI : ℝ)) * (p : ℝ) * DR) +
          ((2 * (D_PHI : ℝ) - (PHI_LO : ℝ)) * (DR - (p : ℝ)) * (q : ℝ)) *
            ((2 * (D_PHI : ℝ) - (PHI_LO : ℝ)) * (DR - (p : ℝ)) * (q : ℝ)))) ≤
        ((PHI_LO : ℝ) * DR + ((PHI_LO : ℝ) - (D_PHI : ℝ)) * (p : ℝ)) *
        ((PHI_LO : ℝ) * DR + ((PHI_LO : ℝ) - (D_PHI : ℝ)) * (p : ℝ)) *
        (D_PHI : ℝ) * ((DR * DR) * (DR * DR)) := by
      exact_mod_cast hok
    let pr : ℝ := (p : ℝ) / DR
    let qr : ℝ := (q : ℝ) / DR
    have hnum_lo : ((PHI_LO : ℝ) * DR + ((PHI_LO : ℝ) - (D_PHI : ℝ)) * (p : ℝ)) /
        ((D_PHI : ℝ) * DR) ≤ phi + (phi - 1) * pr := by
      dsimp only [pr]
      have h1 : (PHI_LO : ℝ) ≤ phi * (D_PHI : ℝ) := (div_le_iff₀ hD_phi_pos).mp hphi_lo
      have h2 : (PHI_LO : ℝ) - (D_PHI : ℝ) ≤ (phi - 1) * (D_PHI : ℝ) := by linarith
      rw [div_le_iff₀ (mul_pos hD_phi_pos hD_pos)]
      have heq : (phi + (phi - 1) * ((p : ℝ) / DR)) * ((D_PHI : ℝ) * DR) =
          phi * (D_PHI : ℝ) * DR + (phi - 1) * (D_PHI : ℝ) * (p : ℝ) := by
        field_simp [hD_pos.ne']
      rw [heq]; nlinarith [hp0r, hD_pos]
    have hnum_lo_pos : 0 ≤ ((PHI_LO : ℝ) * DR + ((PHI_LO : ℝ) - (D_PHI : ℝ)) * (p : ℝ)) /
        ((D_PHI : ℝ) * DR) := by
      have h1 : (0 : ℝ) ≤ (PHI_LO : ℝ) - (D_PHI : ℝ) := by norm_num [PHI_LO, D_PHI]
      have h2 : (0 : ℝ) < (PHI_LO : ℝ) := by norm_num [PHI_LO]
      exact div_nonneg (by nlinarith [hD_pos]) (mul_pos hD_phi_pos hD_pos).le
    have hy_le : (phi - 1) * pr ≤ ((PHI_HI : ℝ) - (D_PHI : ℝ)) * (p : ℝ) / ((D_PHI : ℝ) * DR) := by
      dsimp only [pr]
      have h1 : (phi - 1) * (D_PHI : ℝ) ≤ (PHI_HI : ℝ) - (D_PHI : ℝ) := by
        have := (le_div_iff₀ hD_phi_pos).mp hphi_hi; linarith
      rw [le_div_iff₀ (mul_pos hD_phi_pos hD_pos)]
      have heq : (phi - 1) * ((p : ℝ) / DR) * ((D_PHI : ℝ) * DR) =
          (phi - 1) * (D_PHI : ℝ) * (p : ℝ) := by field_simp [hD_pos.ne']
      rw [heq]; exact mul_le_mul_of_nonneg_right h1 hp0r
    have hy_nn : 0 ≤ (phi - 1) * pr := mul_nonneg (by linarith [phi_lo]) (div_nonneg hp0r hD_pos.le)
    have hDphiD2_pos : (0 : ℝ) < (D_PHI : ℝ) * DR * DR := mul_pos (mul_pos hD_phi_pos hD_pos) hD_pos
    have hz_le : (2 - phi) * (1 - pr) * qr ≤
        (2 * (D_PHI : ℝ) - (PHI_LO : ℝ)) * (DR - (p : ℝ)) * (q : ℝ) /
          ((D_PHI : ℝ) * DR * DR) := by
      dsimp only [pr, qr]
      have h1 : (2 - phi) * (D_PHI : ℝ) ≤ 2 * (D_PHI : ℝ) - (PHI_LO : ℝ) := by
        have := (div_le_iff₀ hD_phi_pos).mp hphi_lo; linarith
      rw [le_div_iff₀ hDphiD2_pos]
      have heq : (2 - phi) * (1 - (p : ℝ) / DR) * ((q : ℝ) / DR) * ((D_PHI : ℝ) * DR * DR) =
          (2 - phi) * (D_PHI : ℝ) * ((DR - (p : ℝ)) * (q : ℝ)) := by
        field_simp [hD_pos.ne']
      rw [heq]
      have hfac : 0 ≤ (DR - (p : ℝ)) * (q : ℝ) := mul_nonneg (by linarith) hq0r
      have hmul := mul_le_mul_of_nonneg_right h1 hfac
      linarith
    have hz_nn : 0 ≤ (2 - phi) * (1 - pr) * qr := by
      have h2 : 0 ≤ 1 - pr := by dsimp only [pr]; rw [sub_nonneg, div_le_one hD_pos]; exact hp1r
      exact mul_nonneg (mul_nonneg (by linarith [phi_hi]) h2) (div_nonneg hq0r hD_pos.le)
    have hphi2_le : phi + 2 ≤ ((PHI_HI : ℝ) + 2 * (D_PHI : ℝ)) / (D_PHI : ℝ) := by
      rw [le_div_iff₀ hD_phi_pos]
      have := (le_div_iff₀ hD_phi_pos).mp hphi_hi; linarith
    have hN2_le : ‖wRay pr qr‖ ^ 2 ≤
        (((D_PHI : ℝ) * DR * DR) ^ 2 +
          (((PHI_HI : ℝ) - (D_PHI : ℝ)) * (p : ℝ) * DR) ^ 2 +
          ((2 * (D_PHI : ℝ) - (PHI_LO : ℝ)) * (DR - (p : ℝ)) * (q : ℝ)) ^ 2) /
        ((D_PHI : ℝ) * DR * DR) ^ 2 := by
      rw [norm_sq_wRay]
      have hy_sq : ((phi - 1) * pr) ^ 2 ≤
          (((PHI_HI : ℝ) - (D_PHI : ℝ)) * (p : ℝ) * DR / ((D_PHI : ℝ) * DR * DR)) ^ 2 := by
        have heq : ((PHI_HI : ℝ) - (D_PHI : ℝ)) * (p : ℝ) * DR / ((D_PHI : ℝ) * DR * DR) =
            ((PHI_HI : ℝ) - (D_PHI : ℝ)) * (p : ℝ) / ((D_PHI : ℝ) * DR) := by
          field_simp [hD_pos.ne', hD_phi_pos.ne']
        rw [heq]; exact pow_le_pow_left₀ hy_nn hy_le 2
      have hz_sq : ((2 - phi) * (1 - pr) * qr) ^ 2 ≤
          ((2 * (D_PHI : ℝ) - (PHI_LO : ℝ)) * (DR - (p : ℝ)) * (q : ℝ) /
            ((D_PHI : ℝ) * DR * DR)) ^ 2 :=
        pow_le_pow_left₀ hz_nn hz_le 2
      have hden_ne : ((D_PHI : ℝ) * DR * DR) ^ 2 ≠ 0 := pow_ne_zero 2 hDphiD2_pos.ne'
      calc 1 + ((phi - 1) * pr) ^ 2 + ((2 - phi) * (1 - pr) * qr) ^ 2
          ≤ 1 + (((PHI_HI : ℝ) - (D_PHI : ℝ)) * (p : ℝ) * DR / ((D_PHI : ℝ) * DR * DR)) ^ 2 +
              ((2 * (D_PHI : ℝ) - (PHI_LO : ℝ)) * (DR - (p : ℝ)) * (q : ℝ) /
                ((D_PHI : ℝ) * DR * DR)) ^ 2 := by linarith
        _ = (((D_PHI : ℝ) * DR * DR) ^ 2 +
              (((PHI_HI : ℝ) - (D_PHI : ℝ)) * (p : ℝ) * DR) ^ 2 +
              ((2 * (D_PHI : ℝ) - (PHI_LO : ℝ)) * (DR - (p : ℝ)) * (q : ℝ)) ^ 2) /
            ((D_PHI : ℝ) * DR * DR) ^ 2 := by
            rw [div_pow, div_pow]; field_simp [hden_ne]
    rw [inner_v5Hat_wRay, div_div]
    have hden_pos : 0 < Real.sqrt (phi + 2) * ‖wRay pr qr‖ :=
      mul_pos (Real.sqrt_pos.mpr (by linarith [phi_pos])) (norm_wRay_pos pr qr)
    have hrhs_nn : 0 ≤ (phi + (phi - 1) * pr) / (Real.sqrt (phi + 2) * ‖wRay pr qr‖) :=
      div_nonneg (by linarith [phi_pos, hy_nn]) hden_pos.le
    have hsq_goal : ((aLo : ℝ) / DR) ^ 2 ≤
        ((phi + (phi - 1) * pr) / (Real.sqrt (phi + 2) * ‖wRay pr qr‖)) ^ 2 := by
      rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (by linarith [phi_pos])]
      rw [div_le_div_iff₀ (pow_pos hD_pos 2)
        (mul_pos (by linarith [phi_pos]) (pow_pos (norm_wRay_pos pr qr) 2))]
      have hphi2_hi_nn : 0 ≤ ((PHI_HI : ℝ) + 2 * (D_PHI : ℝ)) / (D_PHI : ℝ) := by
        norm_num [PHI_HI, D_PHI]
      have h1 : (phi + 2) * ‖wRay pr qr‖ ^ 2 ≤
          (((PHI_HI : ℝ) + 2 * (D_PHI : ℝ)) / (D_PHI : ℝ)) *
          ((((D_PHI : ℝ) * DR * DR) ^ 2 +
            (((PHI_HI : ℝ) - (D_PHI : ℝ)) * (p : ℝ) * DR) ^ 2 +
            ((2 * (D_PHI : ℝ) - (PHI_LO : ℝ)) * (DR - (p : ℝ)) * (q : ℝ)) ^ 2) /
          ((D_PHI : ℝ) * DR * DR) ^ 2) :=
        mul_le_mul hphi2_le hN2_le (sq_nonneg _) hphi2_hi_nn
      have h2 : (((PHI_LO : ℝ) * DR + ((PHI_LO : ℝ) - (D_PHI : ℝ)) * (p : ℝ)) /
          ((D_PHI : ℝ) * DR)) ^ 2 ≤ (phi + (phi - 1) * pr) ^ 2 :=
        pow_le_pow_left₀ hnum_lo_pos hnum_lo 2
      have hscale : ((aLo : ℝ) ^ 2) *
          ((((PHI_HI : ℝ) + 2 * (D_PHI : ℝ)) / (D_PHI : ℝ)) *
          ((((D_PHI : ℝ) * DR * DR) ^ 2 +
            (((PHI_HI : ℝ) - (D_PHI : ℝ)) * (p : ℝ) * DR) ^ 2 +
            ((2 * (D_PHI : ℝ) - (PHI_LO : ℝ)) * (DR - (p : ℝ)) * (q : ℝ)) ^ 2) /
          ((D_PHI : ℝ) * DR * DR) ^ 2)) ≤
          ((((PHI_LO : ℝ) * DR + ((PHI_LO : ℝ) - (D_PHI : ℝ)) * (p : ℝ)) /
            ((D_PHI : ℝ) * DR)) ^ 2) * DR ^ 2 := by
        have hd : (0 : ℝ) < (D_PHI : ℝ) ^ 3 * DR ^ 4 :=
          mul_pos (pow_pos hD_phi_pos 3) (pow_pos hD_pos 4)
        rw [← mul_le_mul_iff_right₀ hd]
        have hL : (D_PHI : ℝ) ^ 3 * DR ^ 4 * (((aLo : ℝ) ^ 2) *
            ((((PHI_HI : ℝ) + 2 * (D_PHI : ℝ)) / (D_PHI : ℝ)) *
            ((((D_PHI : ℝ) * DR * DR) ^ 2 +
              (((PHI_HI : ℝ) - (D_PHI : ℝ)) * (p : ℝ) * DR) ^ 2 +
              ((2 * (D_PHI : ℝ) - (PHI_LO : ℝ)) * (DR - (p : ℝ)) * (q : ℝ)) ^ 2) /
            ((D_PHI : ℝ) * DR * DR) ^ 2))) =
            (aLo : ℝ) * (aLo : ℝ) * ((PHI_HI : ℝ) + 2 * (D_PHI : ℝ)) *
              (((D_PHI : ℝ) * DR * DR) * ((D_PHI : ℝ) * DR * DR) +
                (((PHI_HI : ℝ) - (D_PHI : ℝ)) * (p : ℝ) * DR) *
                  (((PHI_HI : ℝ) - (D_PHI : ℝ)) * (p : ℝ) * DR) +
                ((2 * (D_PHI : ℝ) - (PHI_LO : ℝ)) * (DR - (p : ℝ)) * (q : ℝ)) *
                  ((2 * (D_PHI : ℝ) - (PHI_LO : ℝ)) * (DR - (p : ℝ)) * (q : ℝ))) := by
          field_simp [hD_phi_pos.ne', hD_pos.ne']
        have hR : (D_PHI : ℝ) ^ 3 * DR ^ 4 *
            (((((PHI_LO : ℝ) * DR + ((PHI_LO : ℝ) - (D_PHI : ℝ)) * (p : ℝ)) /
              ((D_PHI : ℝ) * DR)) ^ 2) * DR ^ 2) =
            ((PHI_LO : ℝ) * DR + ((PHI_LO : ℝ) - (D_PHI : ℝ)) * (p : ℝ)) *
            ((PHI_LO : ℝ) * DR + ((PHI_LO : ℝ) - (D_PHI : ℝ)) * (p : ℝ)) *
            (D_PHI : ℝ) * ((DR * DR) * (DR * DR)) := by
          field_simp [hD_phi_pos.ne', hD_pos.ne']
        rw [hL, hR]; exact hreal
      calc (aLo : ℝ) ^ 2 * ((phi + 2) * ‖wRay pr qr‖ ^ 2)
          ≤ (aLo : ℝ) ^ 2 *
              ((((PHI_HI : ℝ) + 2 * (D_PHI : ℝ)) / (D_PHI : ℝ)) *
              ((((D_PHI : ℝ) * DR * DR) ^ 2 +
                (((PHI_HI : ℝ) - (D_PHI : ℝ)) * (p : ℝ) * DR) ^ 2 +
                ((2 * (D_PHI : ℝ) - (PHI_LO : ℝ)) * (DR - (p : ℝ)) * (q : ℝ)) ^ 2) /
              ((D_PHI : ℝ) * DR * DR) ^ 2)) :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ ≤ ((((PHI_LO : ℝ) * DR + ((PHI_LO : ℝ) - (D_PHI : ℝ)) * (p : ℝ)) /
              ((D_PHI : ℝ) * DR)) ^ 2) * DR ^ 2 := hscale
        _ ≤ (phi + (phi - 1) * pr) ^ 2 * DR ^ 2 :=
            mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    exact le_of_sq_le_sq_nn hrhs_nn hsq_goal
  · rw [if_neg ha] at hok; exact absurd hok (by decide)

/-- Soundness of `checkBetaCorner` at a single corner `(p/D, q/D)`. -/
lemma checkBetaCorner_sound {p q bLo : Int}
    (hp0 : 0 ≤ p) (hp1 : p ≤ D) (hq0 : 0 ≤ q)
    (hok : checkBetaCorner p q bLo = true) :
    (bLo : ℝ) / DR ≤ inner ℝ v3Hat (wRay ((p : ℝ) / DR) ((q : ℝ) / DR)) /
      ‖wRay ((p : ℝ) / DR) ((q : ℝ) / DR)‖ := by
  dsimp only [checkBetaCorner] at hok
  by_cases hb : ilt 0 bLo = true
  · rw [if_pos hb] at hok
    simp only [ilt, ile, decide_eq_true_eq] at hb hok
    have hb_pos : (0 : ℝ) < (bLo : ℝ) := by exact_mod_cast hb
    have hp0r : (0 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp0
    have hp1r : (p : ℝ) ≤ DR := by exact_mod_cast hp1
    have hq0r : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq0
    have hD_phi_pos : (0 : ℝ) < (D_PHI : ℝ) := by norm_num [D_PHI]
    have hD_pos : (0 : ℝ) < DR := DR_pos
    have hDphiD2_pos : (0 : ℝ) < (D_PHI : ℝ) * DR * DR := mul_pos (mul_pos hD_phi_pos hD_pos) hD_pos
    have hphi_lo : (PHI_LO : ℝ) / (D_PHI : ℝ) ≤ phi := by
      have := phi_lo; norm_num [PHI_LO, D_PHI] at this ⊢; exact this
    have hphi_hi : phi ≤ (PHI_HI : ℝ) / (D_PHI : ℝ) := by
      have := phi_hi; norm_num [PHI_HI, D_PHI] at this ⊢; exact this
    have hreal : (3 * (bLo : ℝ) * (bLo : ℝ) *
        (((D_PHI : ℝ) * (DR * DR)) * ((D_PHI : ℝ) * (DR * DR)) +
          (((PHI_HI : ℝ) - (D_PHI : ℝ)) * (p : ℝ) * DR) *
            (((PHI_HI : ℝ) - (D_PHI : ℝ)) * (p : ℝ) * DR) +
          ((2 * (D_PHI : ℝ) - (PHI_LO : ℝ)) * (DR - (p : ℝ)) * (q : ℝ)) *
            ((2 * (D_PHI : ℝ) - (PHI_LO : ℝ)) * (DR - (p : ℝ)) * (q : ℝ)))) ≤
        ((PHI_LO : ℝ) * (DR * DR) + (2 * (PHI_LO : ℝ) - 3 * (D_PHI : ℝ)) * (DR - (p : ℝ)) * (q : ℝ)) *
        ((PHI_LO : ℝ) * (DR * DR) + (2 * (PHI_LO : ℝ) - 3 * (D_PHI : ℝ)) * (DR - (p : ℝ)) * (q : ℝ)) *
        (DR * DR) := by
      exact_mod_cast hok
    let pr : ℝ := (p : ℝ) / DR
    let qr : ℝ := (q : ℝ) / DR
    have hnum_lo :
        ((PHI_LO : ℝ) * (DR * DR) + (2 * (PHI_LO : ℝ) - 3 * (D_PHI : ℝ)) * (DR - (p : ℝ)) * (q : ℝ)) /
          ((D_PHI : ℝ) * DR * DR) ≤
        phi + (2 * phi - 3) * (1 - pr) * qr := by
      dsimp only [pr, qr]
      have h1 : (PHI_LO : ℝ) ≤ phi * (D_PHI : ℝ) := (div_le_iff₀ hD_phi_pos).mp hphi_lo
      have h2 : 2 * (PHI_LO : ℝ) - 3 * (D_PHI : ℝ) ≤ (2 * phi - 3) * (D_PHI : ℝ) := by linarith
      rw [div_le_iff₀ hDphiD2_pos]
      have heq : (phi + (2 * phi - 3) * (1 - (p : ℝ) / DR) * ((q : ℝ) / DR)) *
          ((D_PHI : ℝ) * DR * DR) =
          phi * (D_PHI : ℝ) * (DR * DR) +
          (2 * phi - 3) * (D_PHI : ℝ) * ((DR - (p : ℝ)) * (q : ℝ)) := by
        field_simp [hD_pos.ne']
      rw [heq]
      have hfac : 0 ≤ (DR - (p : ℝ)) * (q : ℝ) := mul_nonneg (by linarith) hq0r
      have hmul1 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hD_pos.le hD_pos.le)
      have hmul2 := mul_le_mul_of_nonneg_right h2 hfac
      linarith
    have hnum_lo_pos : 0 ≤
        ((PHI_LO : ℝ) * (DR * DR) + (2 * (PHI_LO : ℝ) - 3 * (D_PHI : ℝ)) * (DR - (p : ℝ)) * (q : ℝ)) /
          ((D_PHI : ℝ) * DR * DR) := by
      have h1 : (0 : ℝ) ≤ 2 * (PHI_LO : ℝ) - 3 * (D_PHI : ℝ) := by norm_num [PHI_LO, D_PHI]
      have h2 : (0 : ℝ) < (PHI_LO : ℝ) := by norm_num [PHI_LO]
      have hfac : 0 ≤ (DR - (p : ℝ)) * (q : ℝ) := mul_nonneg (by linarith) hq0r
      have hterm1 : 0 ≤ (PHI_LO : ℝ) * (DR * DR) := mul_nonneg h2.le (mul_nonneg hD_pos.le hD_pos.le)
      have hterm2 : 0 ≤ (2 * (PHI_LO : ℝ) - 3 * (D_PHI : ℝ)) * ((DR - (p : ℝ)) * (q : ℝ)) :=
        mul_nonneg h1 hfac
      exact div_nonneg (by linarith) hDphiD2_pos.le
    have hy_le : (phi - 1) * pr ≤ ((PHI_HI : ℝ) - (D_PHI : ℝ)) * (p : ℝ) / ((D_PHI : ℝ) * DR) := by
      dsimp only [pr]
      have h1 : (phi - 1) * (D_PHI : ℝ) ≤ (PHI_HI : ℝ) - (D_PHI : ℝ) := by
        have := (le_div_iff₀ hD_phi_pos).mp hphi_hi; linarith
      rw [le_div_iff₀ (mul_pos hD_phi_pos hD_pos)]
      have heq : (phi - 1) * ((p : ℝ) / DR) * ((D_PHI : ℝ) * DR) =
          (phi - 1) * (D_PHI : ℝ) * (p : ℝ) := by field_simp [hD_pos.ne']
      rw [heq]; exact mul_le_mul_of_nonneg_right h1 hp0r
    have hy_nn : 0 ≤ (phi - 1) * pr := mul_nonneg (by linarith [phi_lo]) (div_nonneg hp0r hD_pos.le)
    have hz_le : (2 - phi) * (1 - pr) * qr ≤
        (2 * (D_PHI : ℝ) - (PHI_LO : ℝ)) * (DR - (p : ℝ)) * (q : ℝ) /
          ((D_PHI : ℝ) * DR * DR) := by
      dsimp only [pr, qr]
      have h1 : (2 - phi) * (D_PHI : ℝ) ≤ 2 * (D_PHI : ℝ) - (PHI_LO : ℝ) := by
        have := (div_le_iff₀ hD_phi_pos).mp hphi_lo; linarith
      rw [le_div_iff₀ hDphiD2_pos]
      have heq : (2 - phi) * (1 - (p : ℝ) / DR) * ((q : ℝ) / DR) * ((D_PHI : ℝ) * DR * DR) =
          (2 - phi) * (D_PHI : ℝ) * ((DR - (p : ℝ)) * (q : ℝ)) := by
        field_simp [hD_pos.ne']
      rw [heq]
      have hfac : 0 ≤ (DR - (p : ℝ)) * (q : ℝ) := mul_nonneg (by linarith) hq0r
      have hmul := mul_le_mul_of_nonneg_right h1 hfac
      linarith
    have hz_nn : 0 ≤ (2 - phi) * (1 - pr) * qr := by
      have h2 : 0 ≤ 1 - pr := by dsimp only [pr]; rw [sub_nonneg, div_le_one hD_pos]; exact hp1r
      exact mul_nonneg (mul_nonneg (by linarith [phi_hi]) h2) (div_nonneg hq0r hD_pos.le)
    have hN2_le : ‖wRay pr qr‖ ^ 2 ≤
        (((D_PHI : ℝ) * (DR * DR)) ^ 2 +
          (((PHI_HI : ℝ) - (D_PHI : ℝ)) * (p : ℝ) * DR) ^ 2 +
          ((2 * (D_PHI : ℝ) - (PHI_LO : ℝ)) * (DR - (p : ℝ)) * (q : ℝ)) ^ 2) /
        ((D_PHI : ℝ) * (DR * DR)) ^ 2 := by
      rw [norm_sq_wRay]
      have hy_sq : ((phi - 1) * pr) ^ 2 ≤
          (((PHI_HI : ℝ) - (D_PHI : ℝ)) * (p : ℝ) * DR / ((D_PHI : ℝ) * (DR * DR))) ^ 2 := by
        have heq : ((PHI_HI : ℝ) - (D_PHI : ℝ)) * (p : ℝ) * DR / ((D_PHI : ℝ) * (DR * DR)) =
            ((PHI_HI : ℝ) - (D_PHI : ℝ)) * (p : ℝ) / ((D_PHI : ℝ) * DR) := by
          field_simp [hD_pos.ne', hD_phi_pos.ne']
        rw [heq]; exact pow_le_pow_left₀ hy_nn hy_le 2
      have hz_sq : ((2 - phi) * (1 - pr) * qr) ^ 2 ≤
          ((2 * (D_PHI : ℝ) - (PHI_LO : ℝ)) * (DR - (p : ℝ)) * (q : ℝ) /
            ((D_PHI : ℝ) * (DR * DR))) ^ 2 := by
        have heq : (D_PHI : ℝ) * (DR * DR) = (D_PHI : ℝ) * DR * DR := by ring
        rw [heq]; exact pow_le_pow_left₀ hz_nn hz_le 2
      have hden_ne : ((D_PHI : ℝ) * (DR * DR)) ^ 2 ≠ 0 :=
        pow_ne_zero 2 (mul_ne_zero hD_phi_pos.ne' (mul_ne_zero hD_pos.ne' hD_pos.ne'))
      calc 1 + ((phi - 1) * pr) ^ 2 + ((2 - phi) * (1 - pr) * qr) ^ 2
          ≤ 1 + (((PHI_HI : ℝ) - (D_PHI : ℝ)) * (p : ℝ) * DR / ((D_PHI : ℝ) * (DR * DR))) ^ 2 +
              ((2 * (D_PHI : ℝ) - (PHI_LO : ℝ)) * (DR - (p : ℝ)) * (q : ℝ) /
                ((D_PHI : ℝ) * (DR * DR))) ^ 2 := by linarith
        _ = (((D_PHI : ℝ) * (DR * DR)) ^ 2 +
              (((PHI_HI : ℝ) - (D_PHI : ℝ)) * (p : ℝ) * DR) ^ 2 +
              ((2 * (D_PHI : ℝ) - (PHI_LO : ℝ)) * (DR - (p : ℝ)) * (q : ℝ)) ^ 2) /
            ((D_PHI : ℝ) * (DR * DR)) ^ 2 := by rw [div_pow, div_pow]; field_simp [hden_ne]
    rw [inner_v3Hat_wRay, div_div]
    have hden_pos : 0 < Real.sqrt 3 * ‖wRay pr qr‖ :=
      mul_pos (Real.sqrt_pos.mpr (by norm_num)) (norm_wRay_pos pr qr)
    have hrhs_nn : 0 ≤ (phi + (2 * phi - 3) * (1 - pr) * qr) / (Real.sqrt 3 * ‖wRay pr qr‖) :=
      div_nonneg (hnum_lo_pos.trans hnum_lo) hden_pos.le
    have hsq_goal : ((bLo : ℝ) / DR) ^ 2 ≤
        ((phi + (2 * phi - 3) * (1 - pr) * qr) / (Real.sqrt 3 * ‖wRay pr qr‖)) ^ 2 := by
      rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      rw [div_le_div_iff₀ (pow_pos hD_pos 2)
        (mul_pos (by norm_num) (pow_pos (norm_wRay_pos pr qr) 2))]
      have h2 : (((PHI_LO : ℝ) * (DR * DR) +
            (2 * (PHI_LO : ℝ) - 3 * (D_PHI : ℝ)) * (DR - (p : ℝ)) * (q : ℝ)) /
          ((D_PHI : ℝ) * DR * DR)) ^ 2 ≤ (phi + (2 * phi - 3) * (1 - pr) * qr) ^ 2 :=
        pow_le_pow_left₀ hnum_lo_pos hnum_lo 2
      have hscale : ((bLo : ℝ) ^ 2) * (3 *
          ((((D_PHI : ℝ) * (DR * DR)) ^ 2 +
            (((PHI_HI : ℝ) - (D_PHI : ℝ)) * (p : ℝ) * DR) ^ 2 +
            ((2 * (D_PHI : ℝ) - (PHI_LO : ℝ)) * (DR - (p : ℝ)) * (q : ℝ)) ^ 2) /
          ((D_PHI : ℝ) * (DR * DR)) ^ 2)) ≤
          ((((PHI_LO : ℝ) * (DR * DR) +
              (2 * (PHI_LO : ℝ) - 3 * (D_PHI : ℝ)) * (DR - (p : ℝ)) * (q : ℝ)) /
            ((D_PHI : ℝ) * DR * DR)) ^ 2) * DR ^ 2 := by
        have hd : (0 : ℝ) < (D_PHI : ℝ) ^ 2 * DR ^ 4 :=
          mul_pos (pow_pos hD_phi_pos 2) (pow_pos hD_pos 4)
        rw [← mul_le_mul_iff_right₀ hd]
        have hL : (D_PHI : ℝ) ^ 2 * DR ^ 4 * (((bLo : ℝ) ^ 2) * (3 *
            ((((D_PHI : ℝ) * (DR * DR)) ^ 2 +
              (((PHI_HI : ℝ) - (D_PHI : ℝ)) * (p : ℝ) * DR) ^ 2 +
              ((2 * (D_PHI : ℝ) - (PHI_LO : ℝ)) * (DR - (p : ℝ)) * (q : ℝ)) ^ 2) /
            ((D_PHI : ℝ) * (DR * DR)) ^ 2))) =
            3 * (bLo : ℝ) * (bLo : ℝ) *
              (((D_PHI : ℝ) * (DR * DR)) * ((D_PHI : ℝ) * (DR * DR)) +
                (((PHI_HI : ℝ) - (D_PHI : ℝ)) * (p : ℝ) * DR) *
                  (((PHI_HI : ℝ) - (D_PHI : ℝ)) * (p : ℝ) * DR) +
                ((2 * (D_PHI : ℝ) - (PHI_LO : ℝ)) * (DR - (p : ℝ)) * (q : ℝ)) *
                  ((2 * (D_PHI : ℝ) - (PHI_LO : ℝ)) * (DR - (p : ℝ)) * (q : ℝ))) := by
          field_simp [hD_phi_pos.ne', hD_pos.ne']
        have hR : (D_PHI : ℝ) ^ 2 * DR ^ 4 *
            (((((PHI_LO : ℝ) * (DR * DR) +
                (2 * (PHI_LO : ℝ) - 3 * (D_PHI : ℝ)) * (DR - (p : ℝ)) * (q : ℝ)) /
              ((D_PHI : ℝ) * DR * DR)) ^ 2) * DR ^ 2) =
            ((PHI_LO : ℝ) * (DR * DR) +
              (2 * (PHI_LO : ℝ) - 3 * (D_PHI : ℝ)) * (DR - (p : ℝ)) * (q : ℝ)) *
            ((PHI_LO : ℝ) * (DR * DR) +
              (2 * (PHI_LO : ℝ) - 3 * (D_PHI : ℝ)) * (DR - (p : ℝ)) * (q : ℝ)) *
            (DR * DR) := by
          field_simp [hD_phi_pos.ne', hD_pos.ne']
        rw [hL, hR]; exact hreal
      calc (bLo : ℝ) ^ 2 * (3 * ‖wRay pr qr‖ ^ 2)
          ≤ (bLo : ℝ) ^ 2 * (3 *
              ((((D_PHI : ℝ) * (DR * DR)) ^ 2 +
                (((PHI_HI : ℝ) - (D_PHI : ℝ)) * (p : ℝ) * DR) ^ 2 +
                ((2 * (D_PHI : ℝ) - (PHI_LO : ℝ)) * (DR - (p : ℝ)) * (q : ℝ)) ^ 2) /
              ((D_PHI : ℝ) * (DR * DR)) ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hN2_le (by norm_num)) (sq_nonneg _)
        _ ≤ ((((PHI_LO : ℝ) * (DR * DR) +
                (2 * (PHI_LO : ℝ) - 3 * (D_PHI : ℝ)) * (DR - (p : ℝ)) * (q : ℝ)) /
              ((D_PHI : ℝ) * DR * DR)) ^ 2) * DR ^ 2 := hscale
        _ ≤ (phi + (2 * phi - 3) * (1 - pr) * qr) ^ 2 * DR ^ 2 :=
            mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    exact le_of_sq_le_sq_nn hrhs_nn hsq_goal
  · rw [if_neg hb] at hok; exact absurd hok (by decide)

/-- Box-wide quasiconcave lower bound for `α(p, q)` from the 2 top-`q` corners `(p0, q1)`, `(p1, q1)`. -/
lemma alpha_box_ge {p0 p1 q0 q1 aLo : Int} {p q : ℝ}
    (hp0 : 0 ≤ p0) (hp1 : p1 ≤ D) (hq0 : 0 ≤ q0)
    (hp_lo : (p0 : ℝ) / DR ≤ p) (hp_hi : p ≤ (p1 : ℝ) / DR)
    (hq_lo : (q0 : ℝ) / DR ≤ q) (hq_hi : q ≤ (q1 : ℝ) / DR)
    (ha_pos : 0 < aLo)
    (h01 : checkAlphaCorner p0 q1 aLo = true) (h11 : checkAlphaCorner p1 q1 aLo = true) :
    (aLo : ℝ) / DR ≤ inner ℝ v5Hat (wRay p q) / ‖wRay p q‖ := by
  have hp01 : (p0 : ℝ) / DR ≤ (p1 : ℝ) / DR := hp_lo.trans hp_hi
  have hq01i : q0 ≤ q1 := by
    have : (q0 : ℝ) ≤ (q1 : ℝ) := (div_le_div_iff_of_pos_right DR_pos).mp (hq_lo.trans hq_hi)
    exact_mod_cast this
  have hp01i : p0 ≤ p1 := by
    have : (p0 : ℝ) ≤ (p1 : ℝ) := (div_le_div_iff_of_pos_right DR_pos).mp hp01
    exact_mod_cast this
  have hc0 := checkAlphaCorner_sound hp0 (hp01i.trans hp1) (hq0.trans hq01i) h01
  have hc1 := checkAlphaCorner_sound (hp0.trans hp01i) hp1 (hq0.trans hq01i) h11
  have hat_q1 : (aLo : ℝ) / DR ≤ inner ℝ v5Hat (wRay p ((q1 : ℝ) / DR)) /
      ‖wRay p ((q1 : ℝ) / DR)‖ := by
    by_cases heq : (p0 : ℝ) / DR = (p1 : ℝ) / DR
    · have hp_eq : p = (p0 : ℝ) / DR := le_antisymm (heq ▸ hp_hi) hp_lo
      rwa [hp_eq]
    · have hlt : (p0 : ℝ) / DR < (p1 : ℝ) / DR := lt_of_le_of_ne hp01 heq
      let t : ℝ := (p - (p0 : ℝ) / DR) / ((p1 : ℝ) / DR - (p0 : ℝ) / DR)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hp_lo) (sub_pos.mpr hlt).le
      have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (by linarith)
      have hp_comb : p = (1 - t) * ((p0 : ℝ) / DR) + t * ((p1 : ℝ) / DR) :=
        convex_interp_eq hlt
      have hw_comb : wRay p ((q1 : ℝ) / DR) =
          (1 - t) • wRay ((p0 : ℝ) / DR) ((q1 : ℝ) / DR) +
          t • wRay ((p1 : ℝ) / DR) ((q1 : ℝ) / DR) := by
        ext i; simp only [wRay, hp_comb, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hw_comb]
      exact quasiconcave_inner_div_norm ht0 ht1
        (div_nonneg (by exact_mod_cast ha_pos.le) DR_pos.le)
        (norm_wRay_pos _ _) (norm_wRay_pos _ _) (by rw [← hw_comb]; exact norm_wRay_pos _ _)
        hc0 hc1
  have hnum_eq : inner ℝ v5Hat (wRay p q) = inner ℝ v5Hat (wRay p ((q1 : ℝ) / DR)) := by
    rw [inner_v5Hat_wRay, inner_v5Hat_wRay]
  have hnum_nn : 0 ≤ inner ℝ v5Hat (wRay p ((q1 : ℝ) / DR)) := by
    rw [inner_v5Hat_wRay]
    have hp_nn : 0 ≤ p := le_trans (div_nonneg (by exact_mod_cast hp0) DR_pos.le) hp_lo
    exact div_nonneg (by nlinarith [phi_lo, phi_pos]) (Real.sqrt_nonneg _)
  have hnorm_le : ‖wRay p q‖ ≤ ‖wRay p ((q1 : ℝ) / DR)‖ := by
    apply le_of_sq_le_sq_nn (norm_nonneg _)
    rw [norm_sq_wRay, norm_sq_wRay]
    have hp_le1 : p ≤ 1 := hp_hi.trans ((div_le_one DR_pos).mpr (by exact_mod_cast hp1))
    have hq_nn : 0 ≤ q := le_trans (div_nonneg (by exact_mod_cast hq0) DR_pos.le) hq_lo
    have hfac : 0 ≤ (2 - phi) * (1 - p) := mul_nonneg (by linarith [phi_hi]) (by linarith)
    have hz_sq : ((2 - phi) * (1 - p) * q) ^ 2 ≤ ((2 - phi) * (1 - p) * ((q1 : ℝ) / DR)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hfac hq_nn) (mul_le_mul_of_nonneg_left hq_hi hfac) 2
    linarith
  rw [hnum_eq]
  exact hat_q1.trans (div_le_div_of_nonneg_left hnum_nn (norm_wRay_pos _ _) hnorm_le)

/-- Box-wide quasiconcave lower bound for `β(p, q)` from all 4 corners. -/
lemma beta_box_ge {p0 p1 q0 q1 bLo : Int} {p q : ℝ}
    (hp0 : 0 ≤ p0) (hp1 : p1 ≤ D) (hq0 : 0 ≤ q0)
    (hp_lo : (p0 : ℝ) / DR ≤ p) (hp_hi : p ≤ (p1 : ℝ) / DR)
    (hq_lo : (q0 : ℝ) / DR ≤ q) (hq_hi : q ≤ (q1 : ℝ) / DR)
    (hb_pos : 0 < bLo)
    (h00 : checkBetaCorner p0 q0 bLo = true) (h01 : checkBetaCorner p0 q1 bLo = true)
    (h10 : checkBetaCorner p1 q0 bLo = true) (h11 : checkBetaCorner p1 q1 bLo = true) :
    (bLo : ℝ) / DR ≤ inner ℝ v3Hat (wRay p q) / ‖wRay p q‖ := by
  have hp01 : (p0 : ℝ) / DR ≤ (p1 : ℝ) / DR := hp_lo.trans hp_hi
  have hq01 : (q0 : ℝ) / DR ≤ (q1 : ℝ) / DR := hq_lo.trans hq_hi
  have hq01i : q0 ≤ q1 := by
    have : (q0 : ℝ) ≤ (q1 : ℝ) := (div_le_div_iff_of_pos_right DR_pos).mp hq01
    exact_mod_cast this
  have hp01i : p0 ≤ p1 := by
    have : (p0 : ℝ) ≤ (p1 : ℝ) := (div_le_div_iff_of_pos_right DR_pos).mp hp01
    exact_mod_cast this
  have hm_nn : (0 : ℝ) ≤ (bLo : ℝ) / DR := div_nonneg (by exact_mod_cast hb_pos.le) DR_pos.le
  have hinterp_p : ∀ qf : ℝ,
      (bLo : ℝ) / DR ≤ inner ℝ v3Hat (wRay ((p0 : ℝ) / DR) qf) / ‖wRay ((p0 : ℝ) / DR) qf‖ →
      (bLo : ℝ) / DR ≤ inner ℝ v3Hat (wRay ((p1 : ℝ) / DR) qf) / ‖wRay ((p1 : ℝ) / DR) qf‖ →
      (bLo : ℝ) / DR ≤ inner ℝ v3Hat (wRay p qf) / ‖wRay p qf‖ := by
    intro qf hc0 hc1
    by_cases heq : (p0 : ℝ) / DR = (p1 : ℝ) / DR
    · have hp_eq : p = (p0 : ℝ) / DR := le_antisymm (heq ▸ hp_hi) hp_lo
      rwa [hp_eq]
    · have hlt : (p0 : ℝ) / DR < (p1 : ℝ) / DR := lt_of_le_of_ne hp01 heq
      let t : ℝ := (p - (p0 : ℝ) / DR) / ((p1 : ℝ) / DR - (p0 : ℝ) / DR)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hp_lo) (sub_pos.mpr hlt).le
      have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (by linarith)
      have hp_comb : p = (1 - t) * ((p0 : ℝ) / DR) + t * ((p1 : ℝ) / DR) :=
        convex_interp_eq hlt
      have hw_comb : wRay p qf =
          (1 - t) • wRay ((p0 : ℝ) / DR) qf + t • wRay ((p1 : ℝ) / DR) qf := by
        ext i; simp only [wRay, hp_comb, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hw_comb]
      exact quasiconcave_inner_div_norm ht0 ht1 hm_nn
        (norm_wRay_pos _ _) (norm_wRay_pos _ _) (by rw [← hw_comb]; exact norm_wRay_pos _ _)
        hc0 hc1
  have hq0_bound := hinterp_p ((q0 : ℝ) / DR)
    (checkBetaCorner_sound hp0 (hp01i.trans hp1) hq0 h00)
    (checkBetaCorner_sound (hp0.trans hp01i) hp1 hq0 h10)
  have hq1_bound := hinterp_p ((q1 : ℝ) / DR)
    (checkBetaCorner_sound hp0 (hp01i.trans hp1) (hq0.trans hq01i) h01)
    (checkBetaCorner_sound (hp0.trans hp01i) hp1 (hq0.trans hq01i) h11)
  by_cases heq : (q0 : ℝ) / DR = (q1 : ℝ) / DR
  · have hq_eq : q = (q0 : ℝ) / DR := le_antisymm (heq ▸ hq_hi) hq_lo
    rwa [hq_eq]
  · have hlt : (q0 : ℝ) / DR < (q1 : ℝ) / DR := lt_of_le_of_ne hq01 heq
    let s : ℝ := (q - (q0 : ℝ) / DR) / ((q1 : ℝ) / DR - (q0 : ℝ) / DR)
    have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hq_lo) (sub_pos.mpr hlt).le
    have hs1 : s ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (by linarith)
    have hq_comb : q = (1 - s) * ((q0 : ℝ) / DR) + s * ((q1 : ℝ) / DR) :=
      convex_interp_eq hlt
    have hw_comb : wRay p q =
        (1 - s) • wRay p ((q0 : ℝ) / DR) + s • wRay p ((q1 : ℝ) / DR) := by
      ext i; simp only [wRay, hq_comb, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hw_comb]
    exact quasiconcave_inner_div_norm hs0 hs1 hm_nn
      (norm_wRay_pos _ _) (norm_wRay_pos _ _) (by rw [← hw_comb]; exact norm_wRay_pos _ _)
      hq0_bound hq1_bound

private lemma radicand_bounds {R0 R1 e0 e1 : Int} {R η : ℝ}
    (hR0_geD : D ≤ R0) (he0_nn : 0 ≤ e0) (he1_leD : e1 ≤ D)
    (hR_lo : (R0 : ℝ) / DR ≤ R) (hR_hi : R ≤ (R1 : ℝ) / DR)
    (hη_lo : (e0 : ℝ) / DR ≤ η) (hη_hi : η ≤ (e1 : ℝ) / DR) :
    let r : ℝ := 1 + η * (R - 1)
    ((R0 : ℝ) / DR) ^ 2 - (1 + ((e1 : ℝ) / DR) * ((R0 : ℝ) / DR - 1)) ^ 2 ≤ R ^ 2 - r ^ 2 ∧
    R ^ 2 - r ^ 2 ≤ ((R1 : ℝ) / DR) ^ 2 - (1 + ((e0 : ℝ) / DR) * ((R1 : ℝ) / DR - 1)) ^ 2 ∧
    0 ≤ R ^ 2 - r ^ 2 := by
  intro r
  have hD_pos : (0 : ℝ) < DR := DR_pos
  have hR0r : 1 ≤ (R0 : ℝ) / DR := (one_le_div hD_pos).mpr (by exact_mod_cast hR0_geD)
  have hR1 : 1 ≤ R := hR0r.trans hR_lo
  have hη0 : 0 ≤ η := le_trans (div_nonneg (by exact_mod_cast he0_nn) hD_pos.le) hη_lo
  have hη1 : η ≤ 1 := hη_hi.trans ((div_le_one hD_pos).mpr (by exact_mod_cast he1_leD))
  have he0_r : 0 ≤ (e0 : ℝ) / DR := div_nonneg (by exact_mod_cast he0_nn) hD_pos.le
  have he1_r : (e1 : ℝ) / DR ≤ 1 := (div_le_one hD_pos).mpr (by exact_mod_cast he1_leD)
  have he01_r : (e0 : ℝ) / DR ≤ (e1 : ℝ) / DR := hη_lo.trans hη_hi
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [r]
    have hstep1 : R ^ 2 - (1 + ((e1 : ℝ) / DR) * (R - 1)) ^ 2 ≤ R ^ 2 - (1 + η * (R - 1)) ^ 2 := by
      have h1 : 1 + η * (R - 1) ≤ 1 + ((e1 : ℝ) / DR) * (R - 1) := by nlinarith only [hR1, hη_hi]
      have h2 : 0 ≤ 1 + η * (R - 1) := by nlinarith only [hR1, hη0]
      nlinarith only [h1, h2]
    have hstep2 : ((R0 : ℝ) / DR) ^ 2 - (1 + ((e1 : ℝ) / DR) * ((R0 : ℝ) / DR - 1)) ^ 2 ≤
        R ^ 2 - (1 + ((e1 : ℝ) / DR) * (R - 1)) ^ 2 := by
      have hfac : ∀ X : ℝ, X ^ 2 - (1 + ((e1 : ℝ) / DR) * (X - 1)) ^ 2 =
          (1 - (e1 : ℝ) / DR) * (X - 1) * (X * (1 + (e1 : ℝ) / DR) + (1 - (e1 : ℝ) / DR)) :=
        fun X ↦ by ring
      rw [hfac ((R0 : ℝ) / DR), hfac R]
      have hA : 0 ≤ 1 - (e1 : ℝ) / DR := sub_nonneg.mpr he1_r
      have hB1 : 0 ≤ (R0 : ℝ) / DR - 1 := sub_nonneg.mpr hR0r
      have hB2 : (R0 : ℝ) / DR - 1 ≤ R - 1 := sub_le_sub_right hR_lo 1
      have he1_nn : 0 ≤ (e1 : ℝ) / DR := he0_r.trans he01_r
      have hC1 : 0 ≤ ((R0 : ℝ) / DR) * (1 + (e1 : ℝ) / DR) + (1 - (e1 : ℝ) / DR) := by
        nlinarith only [hR0r, he1_nn, hA]
      have hC2 : ((R0 : ℝ) / DR) * (1 + (e1 : ℝ) / DR) + (1 - (e1 : ℝ) / DR) ≤
          R * (1 + (e1 : ℝ) / DR) + (1 - (e1 : ℝ) / DR) := by
        nlinarith only [hR_lo, he1_nn]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hB2 hA) hC2 hC1 (mul_nonneg hA (hB1.trans hB2))
    exact hstep2.trans hstep1
  · dsimp only [r]
    have hstep1 : R ^ 2 - (1 + η * (R - 1)) ^ 2 ≤ R ^ 2 - (1 + ((e0 : ℝ) / DR) * (R - 1)) ^ 2 := by
      have h1 : 1 + ((e0 : ℝ) / DR) * (R - 1) ≤ 1 + η * (R - 1) := by nlinarith only [hR1, hη_lo]
      have h2 : 0 ≤ 1 + ((e0 : ℝ) / DR) * (R - 1) := by nlinarith only [hR1, he0_r]
      nlinarith only [h1, h2]
    have hstep2 : R ^ 2 - (1 + ((e0 : ℝ) / DR) * (R - 1)) ^ 2 ≤
        ((R1 : ℝ) / DR) ^ 2 - (1 + ((e0 : ℝ) / DR) * ((R1 : ℝ) / DR - 1)) ^ 2 := by
      have hfac : ∀ X : ℝ, X ^ 2 - (1 + ((e0 : ℝ) / DR) * (X - 1)) ^ 2 =
          (1 - (e0 : ℝ) / DR) * (X - 1) * (X * (1 + (e0 : ℝ) / DR) + (1 - (e0 : ℝ) / DR)) :=
        fun X ↦ by ring
      rw [hfac R, hfac ((R1 : ℝ) / DR)]
      have hA : 0 ≤ 1 - (e0 : ℝ) / DR := sub_nonneg.mpr (he01_r.trans he1_r)
      have hB1 : 0 ≤ R - 1 := sub_nonneg.mpr hR1
      have hB2 : R - 1 ≤ (R1 : ℝ) / DR - 1 := sub_le_sub_right hR_hi 1
      have hC1 : 0 ≤ R * (1 + (e0 : ℝ) / DR) + (1 - (e0 : ℝ) / DR) := by
        nlinarith only [hR1, he0_r, hA]
      have hC2 : R * (1 + (e0 : ℝ) / DR) + (1 - (e0 : ℝ) / DR) ≤
          ((R1 : ℝ) / DR) * (1 + (e0 : ℝ) / DR) + (1 - (e0 : ℝ) / DR) := by
        nlinarith only [hR_hi, he0_r]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hB2 hA) hC2 hC1 (mul_nonneg hA (hB1.trans hB2))
    exact hstep1.trans hstep2
  · dsimp only [r]
    have hle : 1 + η * (R - 1) ≤ R := by nlinarith only [hR1, hη1]
    have hnn : 0 ≤ 1 + η * (R - 1) := by nlinarith only [hR1, hη0]
    nlinarith only [hle, hnn]

private lemma ball_lo_of_check {R0 e1 tLo : Int} {R r : ℝ}
    (htLo_nn : 0 ≤ tLo) (hrad_nn : 0 ≤ R ^ 2 - r ^ 2)
    (hrad_lo : ((R0 : ℝ) / DR) ^ 2 - (1 + ((e1 : ℝ) / DR) * ((R0 : ℝ) / DR - 1)) ^ 2 ≤ R ^ 2 - r ^ 2)
    (hok : (ile tLo 0 || ile ((tLo * D) * (tLo * D))
      ((R0 * D) * (R0 * D) - (D * D + e1 * (R0 - D)) * (D * D + e1 * (R0 - D)))) = true) :
    (tLo : ℝ) / DR ≤ Real.sqrt (R ^ 2 - r ^ 2) := by
  have hD_pos : (0 : ℝ) < DR := DR_pos
  simp only [Bool.or_eq_true, ile, decide_eq_true_eq] at hok
  rcases hok with hzero | hsq
  · have : tLo = 0 := le_antisymm hzero htLo_nn
    rw [this]; simp [Real.sqrt_nonneg]
  · have hsq_r : ((tLo : ℝ) * DR) * ((tLo : ℝ) * DR) ≤
        ((R0 : ℝ) * DR) * ((R0 : ℝ) * DR) -
          (DR * DR + (e1 : ℝ) * ((R0 : ℝ) - DR)) * (DR * DR + (e1 : ℝ) * ((R0 : ℝ) - DR)) := by
      exact_mod_cast hsq
    have hsq_scaled : ((tLo : ℝ) / DR) ^ 2 ≤
        ((R0 : ℝ) / DR) ^ 2 - (1 + ((e1 : ℝ) / DR) * ((R0 : ℝ) / DR - 1)) ^ 2 := by
      have hd : (0 : ℝ) < DR ^ 4 := pow_pos hD_pos 4
      rw [← mul_le_mul_iff_right₀ hd]
      have hL : DR ^ 4 * ((tLo : ℝ) / DR) ^ 2 = ((tLo : ℝ) * DR) * ((tLo : ℝ) * DR) := by
        field_simp [hD_pos.ne']
      have hR : DR ^ 4 * (((R0 : ℝ) / DR) ^ 2 - (1 + ((e1 : ℝ) / DR) * ((R0 : ℝ) / DR - 1)) ^ 2) =
          ((R0 : ℝ) * DR) * ((R0 : ℝ) * DR) -
            (DR * DR + (e1 : ℝ) * ((R0 : ℝ) - DR)) * (DR * DR + (e1 : ℝ) * ((R0 : ℝ) - DR)) := by
        field_simp [hD_pos.ne']
      rw [hL, hR]; exact hsq_r
    have hsq_le : ((tLo : ℝ) / DR) ^ 2 ≤ Real.sqrt (R ^ 2 - r ^ 2) ^ 2 := by
      rw [Real.sq_sqrt hrad_nn]; exact hsq_scaled.trans hrad_lo
    exact le_of_sq_le_sq_nn (Real.sqrt_nonneg _) hsq_le

private lemma ball_hi_of_check {R1 e0 tHi : Int} {R r : ℝ}
    (htHi_nn : 0 ≤ tHi) (hrad_nn : 0 ≤ R ^ 2 - r ^ 2)
    (hrad_hi : R ^ 2 - r ^ 2 ≤ ((R1 : ℝ) / DR) ^ 2 - (1 + ((e0 : ℝ) / DR) * ((R1 : ℝ) / DR - 1)) ^ 2)
    (hok : ile ((R1 * D) * (R1 * D) - (D * D + e0 * (R1 - D)) * (D * D + e0 * (R1 - D)))
      ((tHi * D) * (tHi * D)) = true) :
    Real.sqrt (R ^ 2 - r ^ 2) ≤ (tHi : ℝ) / DR := by
  have hD_pos : (0 : ℝ) < DR := DR_pos
  simp only [ile, decide_eq_true_eq] at hok
  have hsq_r : ((R1 : ℝ) * DR) * ((R1 : ℝ) * DR) -
        (DR * DR + (e0 : ℝ) * ((R1 : ℝ) - DR)) * (DR * DR + (e0 : ℝ) * ((R1 : ℝ) - DR)) ≤
      ((tHi : ℝ) * DR) * ((tHi : ℝ) * DR) := by exact_mod_cast hok
  have hsq_scaled : ((R1 : ℝ) / DR) ^ 2 - (1 + ((e0 : ℝ) / DR) * ((R1 : ℝ) / DR - 1)) ^ 2 ≤
      ((tHi : ℝ) / DR) ^ 2 := by
    have hd : (0 : ℝ) < DR ^ 4 := pow_pos hD_pos 4
    rw [← mul_le_mul_iff_right₀ hd]
    have hL : DR ^ 4 * (((R1 : ℝ) / DR) ^ 2 - (1 + ((e0 : ℝ) / DR) * ((R1 : ℝ) / DR - 1)) ^ 2) =
        ((R1 : ℝ) * DR) * ((R1 : ℝ) * DR) -
          (DR * DR + (e0 : ℝ) * ((R1 : ℝ) - DR)) * (DR * DR + (e0 : ℝ) * ((R1 : ℝ) - DR)) := by
      field_simp [hD_pos.ne']
    have hR : DR ^ 4 * ((tHi : ℝ) / DR) ^ 2 = ((tHi : ℝ) * DR) * ((tHi : ℝ) * DR) := by
      field_simp [hD_pos.ne']
    rw [hL, hR]; exact hsq_r
  have hsq_le : Real.sqrt (R ^ 2 - r ^ 2) ^ 2 ≤ ((tHi : ℝ) / DR) ^ 2 := by
    rw [Real.sq_sqrt hrad_nn]; exact hrad_hi.trans hsq_scaled
  exact le_of_sq_le_sq_nn (div_nonneg (by exact_mod_cast htHi_nn) hD_pos.le) hsq_le

private lemma cone_slope_bounds_of_check {R0 R1 kLo kHi : Int} {R : ℝ}
    (hR0_geD : D ≤ R0) (hR_lo : (R0 : ℝ) / DR ≤ R) (hR_hi : R ≤ (R1 : ℝ) / DR)
    (hkHi_nn : 0 ≤ kHi) (hR0_3 : 3 * (D * D) ≤ R0 * R0)
    (hkLo_sq : (kLo * kLo) * (R0 * R0 - D * D) ≤ (R0 * R0 - 3 * (D * D)) * (R0 * R0 - 3 * (D * D)))
    (hkHi_sq : (R1 * R1 - 3 * (D * D)) * (R1 * R1 - 3 * (D * D)) ≤ (kHi * kHi) * (R1 * R1 - D * D)) :
    (kLo : ℝ) / DR ≤ johnConeSlope 4 R ∧ johnConeSlope 4 R ≤ (kHi : ℝ) / DR ∧ 3 ≤ R ^ 2 := by
  have hD_pos : (0 : ℝ) < DR := DR_pos
  have hR0r : 1 ≤ (R0 : ℝ) / DR := (one_le_div hD_pos).mpr (by exact_mod_cast hR0_geD)
  have hR0_sq3 : 3 ≤ ((R0 : ℝ) / DR) ^ 2 := by
    have h1 : 3 * (DR * DR) ≤ (R0 : ℝ) * (R0 : ℝ) := by exact_mod_cast hR0_3
    rw [div_pow, le_div_iff₀ (pow_pos hD_pos 2)]; nlinarith only [h1]
  have hR0_gt1 : 1 < (R0 : ℝ) / DR := by nlinarith only [hR0r, hR0_sq3]
  have hR1_sq3 : 3 ≤ ((R1 : ℝ) / DR) ^ 2 := by
    have h01 : (R0 : ℝ) / DR ≤ (R1 : ℝ) / DR := hR_lo.trans hR_hi
    nlinarith only [hR0r, hR0_sq3, h01]
  have hR2_ge3 : 3 ≤ R ^ 2 := by nlinarith only [hR0r, hR0_sq3, hR_lo]
  have hk_lo_bound : (kLo : ℝ) / DR ≤ johnConeSlope 4 ((R0 : ℝ) / DR) := by
    dsimp only [johnConeSlope]
    have hs0 : 0 < Real.sqrt (((R0 : ℝ) / DR) ^ 2 - 1) := Real.sqrt_pos.mpr (by linarith)
    rw [le_div_iff₀ hs0]
    have hsq_r : ((kLo : ℝ) * (kLo : ℝ)) * ((R0 : ℝ) * (R0 : ℝ) - DR * DR) ≤
        ((R0 : ℝ) * (R0 : ℝ) - 3 * (DR * DR)) * ((R0 : ℝ) * (R0 : ℝ) - 3 * (DR * DR)) := by
      exact_mod_cast hkLo_sq
    have hsq_sc : ((kLo : ℝ) / DR * Real.sqrt (((R0 : ℝ) / DR) ^ 2 - 1)) ^ 2 ≤
        (((R0 : ℝ) / DR) ^ 2 - ((4 : ℕ) - 1 : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      have hd : (0 : ℝ) < DR ^ 4 := pow_pos hD_pos 4
      rw [← mul_le_mul_iff_right₀ hd]
      have hL : DR ^ 4 * (((kLo : ℝ) / DR) ^ 2 * (((R0 : ℝ) / DR) ^ 2 - 1)) =
          ((kLo : ℝ) * (kLo : ℝ)) * ((R0 : ℝ) * (R0 : ℝ) - DR * DR) := by
        field_simp [hD_pos.ne']
      have hR : DR ^ 4 * ((((R0 : ℝ) / DR) ^ 2 - ((4 : ℕ) - 1 : ℝ)) ^ 2) =
          ((R0 : ℝ) * (R0 : ℝ) - 3 * (DR * DR)) * ((R0 : ℝ) * (R0 : ℝ) - 3 * (DR * DR)) := by
        norm_num; field_simp [hD_pos.ne']
      rw [hL, hR]; exact hsq_r
    exact le_of_sq_le_sq_nn (by norm_num; linarith) hsq_sc
  have hk_hi_bound : johnConeSlope 4 ((R1 : ℝ) / DR) ≤ (kHi : ℝ) / DR := by
    dsimp only [johnConeSlope]
    have hs1 : 0 < Real.sqrt (((R1 : ℝ) / DR) ^ 2 - 1) := Real.sqrt_pos.mpr (by linarith)
    rw [div_le_iff₀ hs1]
    have hsq_r : ((R1 : ℝ) * (R1 : ℝ) - 3 * (DR * DR)) * ((R1 : ℝ) * (R1 : ℝ) - 3 * (DR * DR)) ≤
        ((kHi : ℝ) * (kHi : ℝ)) * ((R1 : ℝ) * (R1 : ℝ) - DR * DR) := by
      exact_mod_cast hkHi_sq
    have hsq_sc : (((R1 : ℝ) / DR) ^ 2 - ((4 : ℕ) - 1 : ℝ)) ^ 2 ≤
        ((kHi : ℝ) / DR * Real.sqrt (((R1 : ℝ) / DR) ^ 2 - 1)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      have hd : (0 : ℝ) < DR ^ 4 := pow_pos hD_pos 4
      rw [← mul_le_mul_iff_right₀ hd]
      have hL : DR ^ 4 * ((((R1 : ℝ) / DR) ^ 2 - ((4 : ℕ) - 1 : ℝ)) ^ 2) =
          ((R1 : ℝ) * (R1 : ℝ) - 3 * (DR * DR)) * ((R1 : ℝ) * (R1 : ℝ) - 3 * (DR * DR)) := by
        norm_num; field_simp [hD_pos.ne']
      have hR : DR ^ 4 * (((kHi : ℝ) / DR) ^ 2 * (((R1 : ℝ) / DR) ^ 2 - 1)) =
          ((kHi : ℝ) * (kHi : ℝ)) * ((R1 : ℝ) * (R1 : ℝ) - DR * DR) := by
        field_simp [hD_pos.ne']
      rw [hL, hR]; exact hsq_r
    exact le_of_sq_le_sq_nn
      (mul_nonneg (div_nonneg (by exact_mod_cast hkHi_nn) hD_pos.le) hs1.le) hsq_sc
  exact ⟨hk_lo_bound.trans (johnConeSlope_mono (by omega) hR0_gt1 hR_lo),
    (johnConeSlope_mono (by omega) (hR0_gt1.trans_le hR_lo) hR_hi).trans hk_hi_bound, hR2_ge3⟩

private lemma cone_lo_of_check {R0 R1 e1 tLo kHi : Int} {R r : ℝ}
    (hR1_le2D : R1 ≤ 2 * D) (htLo_nn : 0 ≤ tLo) (hkHi_nn : 0 ≤ kHi)
    (hR_lo : (R0 : ℝ) / DR ≤ R) (hR_hi : R ≤ (R1 : ℝ) / DR)
    (hR1 : 1 ≤ R) (hR2_ge3 : 3 ≤ R ^ 2) (hr_nn : 0 ≤ r) (hr_leR : r ≤ R)
    (hr_hi : r ≤ 1 + ((e1 : ℝ) / DR) * ((R1 : ℝ) / DR - 1))
    (hk_hi_R : johnConeSlope 4 R ≤ (kHi : ℝ) / DR)
    (hcone_lo : (ile tLo 0 || ile (tLo * (D * D))
      (R0 * (D * D) - kHi * (D * D + e1 * (R1 - D)))) = true) :
    (tLo : ℝ) / DR ≤ R - johnConeSlope 4 R * r := by
  have hD_pos : (0 : ℝ) < DR := DR_pos
  simp only [Bool.or_eq_true, ile, decide_eq_true_eq] at hcone_lo
  rcases hcone_lo with hzero | hineq
  · have : tLo = 0 := le_antisymm hzero htLo_nn
    rw [this, Int.cast_zero, zero_div]
    have hR_le2 : R ≤ 2 := by
      have h1 : (R1 : ℝ) / DR ≤ 2 := (div_le_iff₀ hD_pos).mpr (by dsimp only [DR]; exact_mod_cast hR1_le2D)
      exact hR_hi.trans h1
    have hs_gt1 : 1 ≤ Real.sqrt (R ^ 2 - 1) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (R ^ 2 - 1) := Real.sqrt_le_sqrt (by linarith)
    have hk_le1 : johnConeSlope 4 R ≤ 1 := by
      dsimp only [johnConeSlope]
      rw [div_le_one (by linarith)]
      norm_num; nlinarith only [hR1, hR_le2, hs_gt1]
    have hmul_le : johnConeSlope 4 R * r ≤ 1 * R :=
      mul_le_mul hk_le1 hr_leR hr_nn zero_le_one
    linarith
  · have hineq_r : (tLo : ℝ) * (DR * DR) ≤
        (R0 : ℝ) * (DR * DR) - (kHi : ℝ) * (DR * DR + (e1 : ℝ) * ((R1 : ℝ) - DR)) := by
      exact_mod_cast hineq
    have hsc : (tLo : ℝ) / DR ≤
        (R0 : ℝ) / DR - ((kHi : ℝ) / DR) * (1 + ((e1 : ℝ) / DR) * ((R1 : ℝ) / DR - 1)) := by
      have hd : (0 : ℝ) < DR ^ 3 := pow_pos hD_pos 3
      rw [← mul_le_mul_iff_right₀ hd]
      have hL : DR ^ 3 * ((tLo : ℝ) / DR) = (tLo : ℝ) * (DR * DR) := by
        field_simp [hD_pos.ne']
      have hR : DR ^ 3 * ((R0 : ℝ) / DR -
          ((kHi : ℝ) / DR) * (1 + ((e1 : ℝ) / DR) * ((R1 : ℝ) / DR - 1))) =
          (R0 : ℝ) * (DR * DR) - (kHi : ℝ) * (DR * DR + (e1 : ℝ) * ((R1 : ℝ) - DR)) := by
        field_simp [hD_pos.ne']
      rw [hL, hR]; exact hineq_r
    have hk_hi_nn : 0 ≤ (kHi : ℝ) / DR := div_nonneg (by exact_mod_cast hkHi_nn) hD_pos.le
    have hmul : johnConeSlope 4 R * r ≤
        ((kHi : ℝ) / DR) * (1 + ((e1 : ℝ) / DR) * ((R1 : ℝ) / DR - 1)) :=
      mul_le_mul hk_hi_R hr_hi hr_nn hk_hi_nn
    linarith

private lemma cone_hi_of_check {R0 R1 e0 tHi kLo : Int} {R r : ℝ}
    (hR0_geD : D ≤ R0) (he0_nn : 0 ≤ e0) (hkLo_nn : 0 ≤ kLo)
    (hR_hi : R ≤ (R1 : ℝ) / DR)
    (hr_lo : 1 + ((e0 : ℝ) / DR) * ((R0 : ℝ) / DR - 1) ≤ r)
    (hk_lo_R : (kLo : ℝ) / DR ≤ johnConeSlope 4 R)
    (hch : ile (R1 * (D * D) - kLo * (D * D + e0 * (R0 - D))) (tHi * (D * D)) = true) :
    R - johnConeSlope 4 R * r ≤ (tHi : ℝ) / DR := by
  have hD_pos : (0 : ℝ) < DR := DR_pos
  simp only [ile, decide_eq_true_eq] at hch
  have hch_r : (R1 : ℝ) * (DR * DR) - (kLo : ℝ) * (DR * DR + (e0 : ℝ) * ((R0 : ℝ) - DR)) ≤
      (tHi : ℝ) * (DR * DR) := by exact_mod_cast hch
  have hsc : (R1 : ℝ) / DR -
      ((kLo : ℝ) / DR) * (1 + ((e0 : ℝ) / DR) * ((R0 : ℝ) / DR - 1)) ≤ (tHi : ℝ) / DR := by
    have hd : (0 : ℝ) < DR ^ 3 := pow_pos hD_pos 3
    rw [← mul_le_mul_iff_right₀ hd]
    have hL : DR ^ 3 * ((R1 : ℝ) / DR -
        ((kLo : ℝ) / DR) * (1 + ((e0 : ℝ) / DR) * ((R0 : ℝ) / DR - 1))) =
        (R1 : ℝ) * (DR * DR) - (kLo : ℝ) * (DR * DR + (e0 : ℝ) * ((R0 : ℝ) - DR)) := by
      field_simp [hD_pos.ne']
    have hR : DR ^ 3 * ((tHi : ℝ) / DR) = (tHi : ℝ) * (DR * DR) := by
      field_simp [hD_pos.ne']
    rw [hL, hR]; exact hch_r
  have hR0r : 1 ≤ (R0 : ℝ) / DR := (one_le_div hD_pos).mpr (by exact_mod_cast hR0_geD)
  have he0_r : 0 ≤ (e0 : ℝ) / DR := div_nonneg (by exact_mod_cast he0_nn) hD_pos.le
  have hk_lo_nn : 0 ≤ (kLo : ℝ) / DR := div_nonneg (by exact_mod_cast hkLo_nn) hD_pos.le
  have hmul : ((kLo : ℝ) / DR) * (1 + ((e0 : ℝ) / DR) * ((R0 : ℝ) / DR - 1)) ≤
      johnConeSlope 4 R * r :=
    mul_le_mul hk_lo_R hr_lo (by nlinarith only [hR0r, he0_r]) (hk_lo_nn.trans hk_lo_R)
  linarith

/-- Soundness of `checkTBounds`. -/
lemma checkTBounds_sound {R0 R1 e0 e1 tLo tHi kLo kHi : Int} {useCone : Bool}
    {R η : ℝ}
    (hR0_geD : D ≤ R0) (hR1_le2D : R1 ≤ 2 * D) (he0_nn : 0 ≤ e0) (he1_leD : e1 ≤ D)
    (hR_lo : (R0 : ℝ) / DR ≤ R) (hR_hi : R ≤ (R1 : ℝ) / DR)
    (hη_lo : (e0 : ℝ) / DR ≤ η) (hη_hi : η ≤ (e1 : ℝ) / DR)
    (hok : checkTBounds R0 R1 e0 e1 useCone tLo tHi kLo kHi = true) :
    let r : ℝ := 1 + η * (R - 1)
    let t : ℝ := if useCone then min (Real.sqrt (R ^ 2 - r ^ 2)) (R - johnConeSlope 4 R * r)
                 else Real.sqrt (R ^ 2 - r ^ 2)
    (tLo : ℝ) / DR ≤ t ∧ t ≤ (tHi : ℝ) / DR := by
  intro r t
  dsimp only [checkTBounds] at hok
  by_cases ht_ord : (ile 0 tLo && ile tLo tHi) = true
  · rw [if_pos ht_ord] at hok
    simp only [Bool.and_eq_true, ile, decide_eq_true_eq] at ht_ord
    rcases ht_ord with ⟨htLo_nn, htLo_le_hi⟩
    have htHi_nn : 0 ≤ tHi := htLo_nn.trans htLo_le_hi
    have hD_pos : (0 : ℝ) < DR := DR_pos
    have hR0r : 1 ≤ (R0 : ℝ) / DR := (one_le_div hD_pos).mpr (by exact_mod_cast hR0_geD)
    have hR1 : 1 ≤ R := hR0r.trans hR_lo
    have hη0 : 0 ≤ η := le_trans (div_nonneg (by exact_mod_cast he0_nn) hD_pos.le) hη_lo
    have hη1 : η ≤ 1 := hη_hi.trans ((div_le_one hD_pos).mpr (by exact_mod_cast he1_leD))
    have he0_r : 0 ≤ (e0 : ℝ) / DR := div_nonneg (by exact_mod_cast he0_nn) hD_pos.le
    have hr_lo : 1 + ((e0 : ℝ) / DR) * ((R0 : ℝ) / DR - 1) ≤ r := by
      dsimp only [r]; nlinarith only [hR0r, hR_lo, hη_lo, he0_r]
    have hr_hi : r ≤ 1 + ((e1 : ℝ) / DR) * ((R1 : ℝ) / DR - 1) := by
      dsimp only [r]; nlinarith only [hR1, hR_hi, hη0, hη_hi]
    obtain ⟨hrad_lo, hrad_hi, hrad_nn⟩ :=
      radicand_bounds hR0_geD he0_nn he1_leD hR_lo hR_hi hη_lo hη_hi
    cases useCone
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok ⊢
      exact ⟨ball_lo_of_check htLo_nn hrad_nn hrad_lo hok.1,
        ball_hi_of_check htHi_nn hrad_nn hrad_hi hok.2⟩
    · simp only [↓reduceIte, Bool.and_eq_true] at hok ⊢
      rcases hok with ⟨⟨⟨⟨⟨⟨⟨hkLo_nn, hkHi_nn⟩, hR0_3⟩, hkLo_sq⟩, hkHi_sq⟩, hball_lo⟩, hcone_lo⟩, hhi_or⟩
      simp only [ile, decide_eq_true_eq] at hkLo_nn hkHi_nn hR0_3 hkLo_sq hkHi_sq
      obtain ⟨hk_lo_R, hk_hi_R, hR2_ge3⟩ :=
        cone_slope_bounds_of_check hR0_geD hR_lo hR_hi hkHi_nn hR0_3 hkLo_sq hkHi_sq
      have hr_nn : 0 ≤ r := by dsimp only [r]; nlinarith only [hR1, hη0]
      have hr_leR : r ≤ R := by dsimp only [r]; nlinarith only [hR1, hη1]
      constructor
      · exact le_min (ball_lo_of_check htLo_nn hrad_nn hrad_lo hball_lo)
          (cone_lo_of_check hR1_le2D htLo_nn hkHi_nn hR_lo hR_hi hR1 hR2_ge3 hr_nn hr_leR hr_hi
            hk_hi_R hcone_lo)
      · simp only [Bool.or_eq_true] at hhi_or
        rcases hhi_or with hbh | hch
        · exact (min_le_left _ _).trans (ball_hi_of_check htHi_nn hrad_nn hrad_hi hbh)
        · exact (min_le_right _ _).trans
            (cone_hi_of_check hR0_geD he0_nn hkLo_nn hR_hi hr_lo hk_lo_R hch)
  · rw [if_neg ht_ord] at hok; exact absurd hok (by decide)

/-- Soundness of `checkLeaf`. -/
lemma checkLeaf_sound {R0 R1 e0 e1 p0 p1 q0 q1 : Int} {useCone : Bool} {w : LeafWit}
    {R η p q : ℝ}
    (hR0_geD : D ≤ R0) (hR1_le2D : R1 ≤ 2 * D)
    (he0_nn : 0 ≤ e0) (he1_leD : e1 ≤ D)
    (hp0_nn : 0 ≤ p0) (hp1_leD : p1 ≤ D)
    (hq0_nn : 0 ≤ q0)
    (hR_lo : (R0 : ℝ) / DR ≤ R) (hR_hi : R ≤ (R1 : ℝ) / DR)
    (hη_lo : (e0 : ℝ) / DR ≤ η) (hη_hi : η ≤ (e1 : ℝ) / DR)
    (hp_lo : (p0 : ℝ) / DR ≤ p) (hp_hi : p ≤ (p1 : ℝ) / DR)
    (hq_lo : (q0 : ℝ) / DR ≤ q) (hq_hi : q ≤ (q1 : ℝ) / DR)
    (hok : checkLeaf R0 R1 e0 e1 p0 p1 q0 q1 useCone w = true) :
    let r : ℝ := 1 + η * (R - 1)
    let t : ℝ := if useCone then min (Real.sqrt (R ^ 2 - r ^ 2)) (R - johnConeSlope 4 R * r)
                 else Real.sqrt (R ^ 2 - r ^ 2)
    let u' : R3 := ‖wRay p q‖⁻¹ • wRay p q
    ∃ q_dir : R4, (q_dir = mkR4 0 v3Hat ∨ q_dir = mkR4 c0 (s0 • v5Hat)) ∧
      ∃ τ : ℝ, 0 < τ ∧ mkR4 t (r • u') - τ • q_dir ∈ interior (spindle R (mkR4 1 0)) := by
  intro r t u'
  have hD_pos : (0 : ℝ) < DR := DR_pos
  have hR0r : 1 ≤ (R0 : ℝ) / DR := (one_le_div hD_pos).mpr (by exact_mod_cast hR0_geD)
  have hR_ge1 : 1 ≤ R := hR0r.trans hR_lo
  have hη_nn : 0 ≤ η := le_trans (div_nonneg (by exact_mod_cast he0_nn) hD_pos.le) hη_lo
  have hr_ge1 : 1 ≤ r := by dsimp only [r]; nlinarith
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr_ge1
  have hr_lo : ((D * D + e0 * (R0 - D) : Int) : ℝ) / DR ^ 2 ≤ r := by
    dsimp only [r]; push_cast
    have heq : (DR * DR + (e0 : ℝ) * ((R0 : ℝ) - DR)) / DR ^ 2 =
        1 + ((e0 : ℝ) / DR) * ((R0 : ℝ) / DR - 1) := by field_simp [hD_pos.ne']
    rw [heq]
    have h1 : 0 ≤ (e0 : ℝ) / DR := div_nonneg (by exact_mod_cast he0_nn) hD_pos.le
    nlinarith
  have hr_hi : r ≤ ((D * D + e1 * (R1 - D) : Int) : ℝ) / DR ^ 2 := by
    dsimp only [r]; push_cast
    have heq : (DR * DR + (e1 : ℝ) * ((R1 : ℝ) - DR)) / DR ^ 2 =
        1 + ((e1 : ℝ) / DR) * ((R1 : ℝ) / DR - 1) := by field_simp [hD_pos.ne']
    rw [heq]; nlinarith
  have hu'_norm : ‖u'‖ = 1 := by
    dsimp only [u']
    have hw := norm_wRay_pos p q
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw), inv_mul_cancel₀ hw.ne']
  cases w with
  | dod tLo tHi kLo kHi bLo theta =>
    dsimp only [checkLeaf] at hok
    by_cases hcond : (checkTBounds R0 R1 e0 e1 useCone tLo tHi kLo kHi &&
        ilt (-D) theta && ilt theta D && ilt 0 bLo &&
        checkBetaCorner p0 q0 bLo && checkBetaCorner p0 q1 bLo &&
        checkBetaCorner p1 q0 bLo && checkBetaCorner p1 q1 bLo) = true
    · rw [if_pos hcond] at hok
      simp only [Bool.and_eq_true] at hcond
      rcases hcond with ⟨⟨⟨⟨⟨⟨⟨htb, hth_lo⟩, hth_hi⟩, hb_pos⟩, hc00⟩, hc01⟩, hc10⟩, hc11⟩
      simp only [ilt, decide_eq_true_eq] at hth_lo hth_hi hb_pos hok
      obtain ⟨ht_lo, ht_hi⟩ :=
        checkTBounds_sound hR0_geD hR1_le2D he0_nn he1_leD hR_lo hR_hi hη_lo hη_hi htb
      have hβ_ge : (bLo : ℝ) / DR ≤ inner ℝ v3Hat u' := by
        have h1 := beta_box_ge hp0_nn hp1_leD hq0_nn hp_lo hp_hi hq_lo hq_hi
          hb_pos hc00 hc01 hc10 hc11
        have heq : inner ℝ v3Hat u' = inner ℝ v3Hat (wRay p q) / ‖wRay p q‖ := by
          dsimp only [u']; rw [inner_smul_right, div_eq_inv_mul]
        rwa [heq]
      let β : ℝ := inner ℝ v3Hat u'
      have hb_pos_r : (0 : ℝ) < (bLo : ℝ) / DR := div_pos (by exact_mod_cast hb_pos) hD_pos
      have hβ_pos : 0 < β := lt_of_lt_of_le hb_pos_r hβ_ge
      let θ : ℝ := (theta : ℝ) / DR
      have hθ_lo : -1 < θ := by
        dsimp only [θ]; rw [lt_div_iff₀ hD_pos]
        have : -DR < (theta : ℝ) := by exact_mod_cast hth_lo
        linarith
      have hθ_hi : θ < 1 := by
        dsimp only [θ]; rw [div_lt_iff₀ hD_pos]
        have : (theta : ℝ) < DR := by exact_mod_cast hth_hi
        linarith
      refine ⟨mkR4 0 v3Hat, Or.inl rfl, r * β, mul_pos hr_pos hβ_pos, ?_⟩
      apply mem_interior_spindle_of_theta hθ_lo hθ_hi
      have hvec : mkR4 t (r • u') - (r * β) • mkR4 0 v3Hat - (θ * R) • mkR4 1 0 =
          mkR4 (t - θ * R) (r • (u' - β • v3Hat)) := by
        rw [mkR4_smul, mkR4_smul, mkR4_sub, mkR4_sub, mul_zero, sub_zero, mul_one,
          smul_zero, sub_zero, smul_sub, mul_smul]
      rw [hvec, norm_sq_mkR4]
      let d1LoI : Int := if ile 0 theta then tLo * D - theta * R1 else tLo * D - theta * R0
      let d1HiI : Int := if ile 0 theta then tHi * D - theta * R0 else tHi * D - theta * R1
      have hd1_lo : (d1LoI : ℝ) / DR ^ 2 ≤ t - θ * R := by
        dsimp only [d1LoI, θ]; split_ifs with hth
        · simp only [ile, decide_eq_true_eq] at hth
          have hth0 : (0 : ℝ) ≤ (theta : ℝ) := by exact_mod_cast hth
          have heq : (((tLo * D - theta * R1 : Int) : ℝ)) / DR ^ 2 =
              (tLo : ℝ) / DR - ((theta : ℝ) / DR) * ((R1 : ℝ) / DR) := by
            push_cast; field_simp [hD_pos.ne']
          rw [heq]
          have : ((theta : ℝ) / DR) * R ≤ ((theta : ℝ) / DR) * ((R1 : ℝ) / DR) :=
            mul_le_mul_of_nonneg_left hR_hi (div_nonneg hth0 hD_pos.le)
          linarith
        · simp only [ile, decide_eq_true_eq] at hth
          have hth0 : (theta : ℝ) ≤ 0 := by
            have : theta ≤ 0 := by omega
            exact_mod_cast this
          have heq : (((tLo * D - theta * R0 : Int) : ℝ)) / DR ^ 2 =
              (tLo : ℝ) / DR - ((theta : ℝ) / DR) * ((R0 : ℝ) / DR) := by
            push_cast; field_simp [hD_pos.ne']
          rw [heq]
          have : ((theta : ℝ) / DR) * R ≤ ((theta : ℝ) / DR) * ((R0 : ℝ) / DR) :=
            mul_le_mul_of_nonpos_left hR_lo (div_nonpos_of_nonpos_of_nonneg hth0 hD_pos.le)
          linarith
      have hd1_hi : t - θ * R ≤ (d1HiI : ℝ) / DR ^ 2 := by
        dsimp only [d1HiI, θ]; split_ifs with hth
        · simp only [ile, decide_eq_true_eq] at hth
          have hth0 : (0 : ℝ) ≤ (theta : ℝ) := by exact_mod_cast hth
          have heq : (((tHi * D - theta * R0 : Int) : ℝ)) / DR ^ 2 =
              (tHi : ℝ) / DR - ((theta : ℝ) / DR) * ((R0 : ℝ) / DR) := by
            push_cast; field_simp [hD_pos.ne']
          rw [heq]
          have : ((theta : ℝ) / DR) * ((R0 : ℝ) / DR) ≤ ((theta : ℝ) / DR) * R :=
            mul_le_mul_of_nonneg_left hR_lo (div_nonneg hth0 hD_pos.le)
          linarith
        · simp only [ile, decide_eq_true_eq] at hth
          have hth0 : (theta : ℝ) ≤ 0 := by
            have : theta ≤ 0 := by omega
            exact_mod_cast this
          have heq : (((tHi * D - theta * R1 : Int) : ℝ)) / DR ^ 2 =
              (tHi : ℝ) / DR - ((theta : ℝ) / DR) * ((R1 : ℝ) / DR) := by
            push_cast; field_simp [hD_pos.ne']
          rw [heq]
          have : ((theta : ℝ) / DR) * ((R1 : ℝ) / DR) ≤ ((theta : ℝ) / DR) * R :=
            mul_le_mul_of_nonpos_left hR_hi (div_nonpos_of_nonpos_of_nonneg hth0 hD_pos.le)
          linarith
      have hp1_le : (t - θ * R) ^ 2 ≤ ((imax (d1LoI * d1LoI) (d1HiI * d1HiI) : Int) : ℝ) / DR ^ 4 := by
        have hsq := sq_le_max_sq hd1_lo hd1_hi
        rw [int_imax_cast]
        have heq : max (((d1LoI * d1LoI : Int) : ℝ)) (((d1HiI * d1HiI : Int) : ℝ)) / DR ^ 4 =
            max (((d1LoI : ℝ) / DR ^ 2) ^ 2) (((d1HiI : ℝ) / DR ^ 2) ^ 2) := by
          rw [max_div_pos (pow_pos hD_pos 4)]
          push_cast; rw [div_pow, div_pow, sq, sq]; ring_nf
        rwa [heq]
      have hsub_norm_sq : ‖u' - β • v3Hat‖ ^ 2 = 1 - β ^ 2 := by
        rw [norm_sub_sq_real, hu'_norm, inner_smul_right, norm_smul, Real.norm_eq_abs,
          v3Hat_norm, mul_one, sq_abs]
        have hcomm : inner ℝ u' v3Hat = β := real_inner_comm v3Hat u'
        rw [hcomm]; ring
      have hpp_eq : ‖r • (u' - β • v3Hat)‖ ^ 2 = r ^ 2 * (1 - β ^ 2) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, mul_pow, hsub_norm_sq]
      have hpp_le : ‖r • (u' - β • v3Hat)‖ ^ 2 ≤
          (((D * D + e1 * (R1 - D) : Int) : ℝ) ^ 2 * (DR ^ 2 - (bLo : ℝ) ^ 2)) / DR ^ 6 := by
        rw [hpp_eq]
        have h1mb_nn : 0 ≤ 1 - β ^ 2 := by rw [← hsub_norm_sq]; exact sq_nonneg _
        have h1mb_le : 1 - β ^ 2 ≤ 1 - ((bLo : ℝ) / DR) ^ 2 := by
          have : ((bLo : ℝ) / DR) ^ 2 ≤ β ^ 2 := pow_le_pow_left₀ hb_pos_r.le hβ_ge 2
          linarith
        have hr2_le : r ^ 2 ≤ (((D * D + e1 * (R1 - D) : Int) : ℝ) / DR ^ 2) ^ 2 :=
          pow_le_pow_left₀ hr_pos.le hr_hi 2
        have hprod : r ^ 2 * (1 - β ^ 2) ≤
            (((D * D + e1 * (R1 - D) : Int) : ℝ) / DR ^ 2) ^ 2 * (1 - ((bLo : ℝ) / DR) ^ 2) :=
          mul_le_mul hr2_le h1mb_le h1mb_nn (sq_nonneg _)
        have heq : (((D * D + e1 * (R1 - D) : Int) : ℝ) / DR ^ 2) ^ 2 * (1 - ((bLo : ℝ) / DR) ^ 2) =
            (((D * D + e1 * (R1 - D) : Int) : ℝ) ^ 2 * (DR ^ 2 - (bLo : ℝ) ^ 2)) / DR ^ 6 := by
          field_simp [hD_pos.ne']
        linarith
      have hok_r :
          ((imax (d1LoI * d1LoI) (d1HiI * d1HiI) : Int) : ℝ) * (DR * DR) +
            (((D * D + e1 * (R1 - D) : Int) : ℝ) * ((D * D + e1 * (R1 - D) : Int) : ℝ)) *
              (DR * DR - (bLo : ℝ) * (bLo : ℝ)) <
          ((D - iabs theta : Int) : ℝ) * ((D - iabs theta : Int) : ℝ) * ((DR * DR) * (DR * DR)) := by
        exact_mod_cast hok
      have hfinal : ((imax (d1LoI * d1LoI) (d1HiI * d1HiI) : Int) : ℝ) / DR ^ 4 +
          (((D * D + e1 * (R1 - D) : Int) : ℝ) ^ 2 * (DR ^ 2 - (bLo : ℝ) ^ 2)) / DR ^ 6 <
          (1 - |θ|) ^ 2 := by
        have hd : (0 : ℝ) < DR ^ 6 := pow_pos hD_pos 6
        rw [← mul_lt_mul_iff_right₀ hd]
        have hL : DR ^ 6 * (((imax (d1LoI * d1LoI) (d1HiI * d1HiI) : Int) : ℝ) / DR ^ 4 +
            (((D * D + e1 * (R1 - D) : Int) : ℝ) ^ 2 * (DR ^ 2 - (bLo : ℝ) ^ 2)) / DR ^ 6) =
            ((imax (d1LoI * d1LoI) (d1HiI * d1HiI) : Int) : ℝ) * (DR * DR) +
            (((D * D + e1 * (R1 - D) : Int) : ℝ) * ((D * D + e1 * (R1 - D) : Int) : ℝ)) *
              (DR * DR - (bLo : ℝ) * (bLo : ℝ)) := by
          field_simp [hD_pos.ne']
        have hR : DR ^ 6 * (1 - |θ|) ^ 2 =
            ((D - iabs theta : Int) : ℝ) * ((D - iabs theta : Int) : ℝ) * ((DR * DR) * (DR * DR)) := by
          dsimp only [θ]; rw [abs_div, abs_of_pos hD_pos, Int.cast_sub, int_iabs_cast]
          field_simp [hD_pos.ne']
        rw [hL, hR]; exact hok_r
      linarith
    · rw [if_neg hcond] at hok; exact absurd hok (by decide)
  | ico tLo tHi kLo kHi aLo tau theta =>
    dsimp only [checkLeaf] at hok
    by_cases hcond : (checkTBounds R0 R1 e0 e1 useCone tLo tHi kLo kHi &&
        ilt (-D) theta && ilt theta D && ilt 0 aLo && ilt 0 tau &&
        checkAlphaCorner p0 q1 aLo && checkAlphaCorner p1 q1 aLo) = true
    · rw [if_pos hcond] at hok
      simp only [Bool.and_eq_true] at hcond
      rcases hcond with ⟨⟨⟨⟨⟨⟨htb, hth_lo⟩, hth_hi⟩, ha_pos⟩, htau_pos⟩, hc01⟩, hc11⟩
      simp only [ilt, decide_eq_true_eq] at hth_lo hth_hi ha_pos htau_pos hok
      obtain ⟨ht_lo, ht_hi⟩ :=
        checkTBounds_sound hR0_geD hR1_le2D he0_nn he1_leD hR_lo hR_hi hη_lo hη_hi htb
      have hα_ge : (aLo : ℝ) / DR ≤ inner ℝ v5Hat u' := by
        have h1 := alpha_box_ge hp0_nn hp1_leD hq0_nn hp_lo hp_hi hq_lo hq_hi
          ha_pos hc01 hc11
        have heq : inner ℝ v5Hat u' = inner ℝ v5Hat (wRay p q) / ‖wRay p q‖ := by
          dsimp only [u']; rw [inner_smul_right, div_eq_inv_mul]
        rwa [heq]
      let α : ℝ := inner ℝ v5Hat u'
      let τ : ℝ := (tau : ℝ) / DR
      have hτ_pos : 0 < τ := div_pos (by exact_mod_cast htau_pos) hD_pos
      let θ : ℝ := (theta : ℝ) / DR
      have hθ_lo : -1 < θ := by
        dsimp only [θ]; rw [lt_div_iff₀ hD_pos]
        have : -DR < (theta : ℝ) := by exact_mod_cast hth_lo
        linarith
      have hθ_hi : θ < 1 := by
        dsimp only [θ]; rw [div_lt_iff₀ hD_pos]
        have : (theta : ℝ) < DR := by exact_mod_cast hth_hi
        linarith
      have hCSD_pos : (0 : ℝ) < (CS_D : ℝ) := by norm_num [CS_D]
      have hc0_eq : c0 = (C0_N : ℝ) / (CS_D : ℝ) := by norm_num [c0, C0_N, CS_D]
      have hs0_eq : s0 = (S0_N : ℝ) / (CS_D : ℝ) := by norm_num [s0, S0_N, CS_D]
      refine ⟨mkR4 c0 (s0 • v5Hat), Or.inr rfl, τ, hτ_pos, ?_⟩
      apply mem_interior_spindle_of_theta hθ_lo hθ_hi
      have hvec : mkR4 t (r • u') - τ • mkR4 c0 (s0 • v5Hat) - (θ * R) • mkR4 1 0 =
          mkR4 (t - c0 * τ - θ * R) (r • u' - (s0 * τ) • v5Hat) := by
        rw [mkR4_smul, mkR4_smul, mkR4_sub, mkR4_sub, mul_one, smul_zero, sub_zero]
        congr 1
        · ring
        · rw [show τ • s0 • v5Hat = (s0 * τ) • v5Hat by rw [smul_smul, mul_comm]]
      rw [hvec, norm_sq_mkR4]
      let d1LoI : Int := if ile 0 theta then CS_D * (tLo * D - theta * R1) - C0_N * tau * D
                         else CS_D * (tLo * D - theta * R0) - C0_N * tau * D
      let d1HiI : Int := if ile 0 theta then CS_D * (tHi * D - theta * R0) - C0_N * tau * D
                         else CS_D * (tHi * D - theta * R1) - C0_N * tau * D
      have hd1_lo : (d1LoI : ℝ) / ((CS_D : ℝ) * DR ^ 2) ≤ t - c0 * τ - θ * R := by
        dsimp only [d1LoI, θ, τ]; rw [hc0_eq]; split_ifs with hth
        · simp only [ile, decide_eq_true_eq] at hth
          have hth0 : (0 : ℝ) ≤ (theta : ℝ) := by exact_mod_cast hth
          have heq : (((CS_D * (tLo * D - theta * R1) - C0_N * tau * D : Int) : ℝ)) /
              ((CS_D : ℝ) * DR ^ 2) =
              (tLo : ℝ) / DR - ((C0_N : ℝ) / (CS_D : ℝ)) * ((tau : ℝ) / DR) -
                ((theta : ℝ) / DR) * ((R1 : ℝ) / DR) := by
            push_cast; field_simp [hCSD_pos.ne', hD_pos.ne']; ring
          rw [heq]
          have : ((theta : ℝ) / DR) * R ≤ ((theta : ℝ) / DR) * ((R1 : ℝ) / DR) :=
            mul_le_mul_of_nonneg_left hR_hi (div_nonneg hth0 hD_pos.le)
          linarith
        · simp only [ile, decide_eq_true_eq] at hth
          have hth0 : (theta : ℝ) ≤ 0 := by
            have : theta ≤ 0 := by omega
            exact_mod_cast this
          have heq : (((CS_D * (tLo * D - theta * R0) - C0_N * tau * D : Int) : ℝ)) /
              ((CS_D : ℝ) * DR ^ 2) =
              (tLo : ℝ) / DR - ((C0_N : ℝ) / (CS_D : ℝ)) * ((tau : ℝ) / DR) -
                ((theta : ℝ) / DR) * ((R0 : ℝ) / DR) := by
            push_cast; field_simp [hCSD_pos.ne', hD_pos.ne']; ring
          rw [heq]
          have : ((theta : ℝ) / DR) * R ≤ ((theta : ℝ) / DR) * ((R0 : ℝ) / DR) :=
            mul_le_mul_of_nonpos_left hR_lo (div_nonpos_of_nonpos_of_nonneg hth0 hD_pos.le)
          linarith
      have hd1_hi : t - c0 * τ - θ * R ≤ (d1HiI : ℝ) / ((CS_D : ℝ) * DR ^ 2) := by
        dsimp only [d1HiI, θ, τ]; rw [hc0_eq]; split_ifs with hth
        · simp only [ile, decide_eq_true_eq] at hth
          have hth0 : (0 : ℝ) ≤ (theta : ℝ) := by exact_mod_cast hth
          have heq : (((CS_D * (tHi * D - theta * R0) - C0_N * tau * D : Int) : ℝ)) /
              ((CS_D : ℝ) * DR ^ 2) =
              (tHi : ℝ) / DR - ((C0_N : ℝ) / (CS_D : ℝ)) * ((tau : ℝ) / DR) -
                ((theta : ℝ) / DR) * ((R0 : ℝ) / DR) := by
            push_cast; field_simp [hCSD_pos.ne', hD_pos.ne']; ring
          rw [heq]
          have : ((theta : ℝ) / DR) * ((R0 : ℝ) / DR) ≤ ((theta : ℝ) / DR) * R :=
            mul_le_mul_of_nonneg_left hR_lo (div_nonneg hth0 hD_pos.le)
          linarith
        · simp only [ile, decide_eq_true_eq] at hth
          have hth0 : (theta : ℝ) ≤ 0 := by
            have : theta ≤ 0 := by omega
            exact_mod_cast this
          have heq : (((CS_D * (tHi * D - theta * R1) - C0_N * tau * D : Int) : ℝ)) /
              ((CS_D : ℝ) * DR ^ 2) =
              (tHi : ℝ) / DR - ((C0_N : ℝ) / (CS_D : ℝ)) * ((tau : ℝ) / DR) -
                ((theta : ℝ) / DR) * ((R1 : ℝ) / DR) := by
            push_cast; field_simp [hCSD_pos.ne', hD_pos.ne']; ring
          rw [heq]
          have : ((theta : ℝ) / DR) * ((R1 : ℝ) / DR) ≤ ((theta : ℝ) / DR) * R :=
            mul_le_mul_of_nonpos_left hR_hi (div_nonpos_of_nonpos_of_nonneg hth0 hD_pos.le)
          linarith
      have hden4_pos : (0 : ℝ) < (CS_D : ℝ) ^ 2 * DR ^ 4 :=
        mul_pos (pow_pos hCSD_pos 2) (pow_pos hD_pos 4)
      have hp1_le : (t - c0 * τ - θ * R) ^ 2 ≤
          ((imax (d1LoI * d1LoI) (d1HiI * d1HiI) : Int) : ℝ) / ((CS_D : ℝ) ^ 2 * DR ^ 4) := by
        have hsq := sq_le_max_sq hd1_lo hd1_hi
        rw [int_imax_cast]
        have heq : max (((d1LoI * d1LoI : Int) : ℝ)) (((d1HiI * d1HiI : Int) : ℝ)) /
              ((CS_D : ℝ) ^ 2 * DR ^ 4) =
            max (((d1LoI : ℝ) / ((CS_D : ℝ) * DR ^ 2)) ^ 2)
              (((d1HiI : ℝ) / ((CS_D : ℝ) * DR ^ 2)) ^ 2) := by
          rw [max_div_pos hden4_pos]
          push_cast; rw [div_pow, div_pow, mul_pow, sq, sq]; ring_nf
        rwa [heq]
      let rLoI : Int := D * D + e0 * (R0 - D)
      let rHiI : Int := D * D + e1 * (R1 - D)
      let ppLoI : Int := (CS_D * rLoI) * (CS_D * rLoI) - 2 * (CS_D * rLoI) * S0_N * tau * aLo +
          (S0_N * tau * D) * (S0_N * tau * D)
      let ppHiI : Int := (CS_D * rHiI) * (CS_D * rHiI) - 2 * (CS_D * rHiI) * S0_N * tau * aLo +
          (S0_N * tau * D) * (S0_N * tau * D)
      have hpp_eq : ‖r • u' - (s0 * τ) • v5Hat‖ ^ 2 =
          r ^ 2 - 2 * r * (s0 * τ) * α + (s0 * τ) ^ 2 := by
        have hru : ‖r • u'‖ = |r| := by rw [norm_smul, Real.norm_eq_abs, hu'_norm, mul_one]
        have hsv : ‖(s0 * τ) • v5Hat‖ = |s0 * τ| := by
          rw [norm_smul, Real.norm_eq_abs, v5Hat_norm, mul_one]
        rw [norm_sub_sq_real, hru, hsv, sq_abs, sq_abs,
          inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        have hcomm : inner ℝ u' v5Hat = α := real_inner_comm v5Hat u'
        rw [hcomm]; ring
      have hpp_step1 : ‖r • u' - (s0 * τ) • v5Hat‖ ^ 2 ≤
          r ^ 2 - 2 * (s0 * τ * ((aLo : ℝ) / DR)) * r + (s0 * τ) ^ 2 := by
        rw [hpp_eq]
        have hsτ : 0 < s0 * τ := mul_pos (by norm_num [s0]) hτ_pos
        have hmul : 2 * r * (s0 * τ) * ((aLo : ℝ) / DR) ≤ 2 * r * (s0 * τ) * α :=
          mul_le_mul_of_nonneg_left hα_ge (by positivity)
        linarith
      have hpp_le : ‖r • u' - (s0 * τ) • v5Hat‖ ^ 2 ≤
          ((imax ppLoI ppHiI : Int) : ℝ) / ((CS_D : ℝ) ^ 2 * DR ^ 4) := by
        have hq := quad_monic_le_max (A := s0 * τ * ((aLo : ℝ) / DR)) (B := (s0 * τ) ^ 2) hr_lo hr_hi
        have hlo_eq : ((rLoI : ℝ) / DR ^ 2) ^ 2 -
            2 * (s0 * τ * ((aLo : ℝ) / DR)) * ((rLoI : ℝ) / DR ^ 2) + (s0 * τ) ^ 2 =
            (ppLoI : ℝ) / ((CS_D : ℝ) ^ 2 * DR ^ 4) := by
          dsimp only [ppLoI, τ]; rw [hs0_eq]; push_cast
          field_simp [hCSD_pos.ne', hD_pos.ne']
        have hhi_eq : ((rHiI : ℝ) / DR ^ 2) ^ 2 -
            2 * (s0 * τ * ((aLo : ℝ) / DR)) * ((rHiI : ℝ) / DR ^ 2) + (s0 * τ) ^ 2 =
            (ppHiI : ℝ) / ((CS_D : ℝ) ^ 2 * DR ^ 4) := by
          dsimp only [ppHiI, τ]; rw [hs0_eq]; push_cast
          field_simp [hCSD_pos.ne', hD_pos.ne']
        rw [hlo_eq, hhi_eq, ← max_div_pos hden4_pos, ← int_imax_cast] at hq
        exact hpp_step1.trans hq
      have hok_r :
          ((imax (d1LoI * d1LoI) (d1HiI * d1HiI) : Int) : ℝ) + ((imax ppLoI ppHiI : Int) : ℝ) <
          ((CS_D * (D - iabs theta) * D : Int) : ℝ) * ((CS_D * (D - iabs theta) * D : Int) : ℝ) := by
        exact_mod_cast hok
      have hfinal : ((imax (d1LoI * d1LoI) (d1HiI * d1HiI) : Int) : ℝ) / ((CS_D : ℝ) ^ 2 * DR ^ 4) +
          ((imax ppLoI ppHiI : Int) : ℝ) / ((CS_D : ℝ) ^ 2 * DR ^ 4) < (1 - |θ|) ^ 2 := by
        rw [← mul_lt_mul_iff_right₀ hden4_pos]
        have hL : (CS_D : ℝ) ^ 2 * DR ^ 4 *
            (((imax (d1LoI * d1LoI) (d1HiI * d1HiI) : Int) : ℝ) / ((CS_D : ℝ) ^ 2 * DR ^ 4) +
              ((imax ppLoI ppHiI : Int) : ℝ) / ((CS_D : ℝ) ^ 2 * DR ^ 4)) =
            ((imax (d1LoI * d1LoI) (d1HiI * d1HiI) : Int) : ℝ) + ((imax ppLoI ppHiI : Int) : ℝ) := by
          field_simp [hCSD_pos.ne', hD_pos.ne']
        have hR : (CS_D : ℝ) ^ 2 * DR ^ 4 * (1 - |θ|) ^ 2 =
            ((CS_D * (D - iabs theta) * D : Int) : ℝ) *
              ((CS_D * (D - iabs theta) * D : Int) : ℝ) := by
          dsimp only [θ]; rw [abs_div, abs_of_pos hD_pos]
          push_cast; rw [int_iabs_cast]
          field_simp [hD_pos.ne']
        rw [hL, hR]; exact hok_r
      linarith
    · rw [if_neg hcond] at hok; exact absurd hok (by decide)

/-- **Structural-Induction Soundness Theorem for `checkTree`**. -/
theorem checkTree_sound (tree : BoxTree) :
    ∀ {R0 R1 e0 e1 p0 p1 q0 q1 : Int} {useCone : Bool} {R η p q : ℝ},
      D ≤ R0 → R1 ≤ 2 * D → 0 ≤ e0 → e1 ≤ D → 0 ≤ p0 → p1 ≤ D → 0 ≤ q0 → q1 ≤ D →
      (R0 : ℝ) / DR ≤ R → R ≤ (R1 : ℝ) / DR →
      (e0 : ℝ) / DR ≤ η → η ≤ (e1 : ℝ) / DR →
      (p0 : ℝ) / DR ≤ p → p ≤ (p1 : ℝ) / DR →
      (q0 : ℝ) / DR ≤ q → q ≤ (q1 : ℝ) / DR →
      checkTree tree R0 R1 e0 e1 p0 p1 q0 q1 useCone = true →
      let r : ℝ := 1 + η * (R - 1)
      let t : ℝ := if useCone then min (Real.sqrt (R ^ 2 - r ^ 2)) (R - johnConeSlope 4 R * r)
                   else Real.sqrt (R ^ 2 - r ^ 2)
      let u' : R3 := ‖wRay p q‖⁻¹ • wRay p q
      ∃ q_dir : R4, (q_dir = mkR4 0 v3Hat ∨ q_dir = mkR4 c0 (s0 • v5Hat)) ∧
        ∃ τ : ℝ, 0 < τ ∧ mkR4 t (r • u') - τ • q_dir ∈ interior (spindle R (mkR4 1 0)) := by
  induction tree with
  | leaf w =>
    intro R0 R1 e0 e1 p0 p1 q0 q1 useCone R η p q hR0 hR1 he0 he1 hp0 hp1 hq0 _
      hRlo hRhi hηlo hηhi hplo hphi hqlo hqhi hok
    exact checkLeaf_sound hR0 hR1 he0 he1 hp0 hp1 hq0
      hRlo hRhi hηlo hηhi hplo hphi hqlo hqhi hok
  | split dim mid left right ihL ihR =>
    intro R0 R1 e0 e1 p0 p1 q0 q1 useCone R η p q hR0 hR1 he0 he1 hp0 hp1 hq0 hq1
      hRlo hRhi hηlo hηhi hplo hphi hqlo hqhi hok
    fin_cases dim <;>
      simp only [checkTree, Bool.and_eq_true, ile, decide_eq_true_eq] at hok
    · rcases hok with ⟨⟨⟨hlo, hhi⟩, hL⟩, hR⟩
      by_cases hcmp : R ≤ (mid : ℝ) / DR
      · exact ihL hR0 (hhi.trans hR1) he0 he1 hp0 hp1 hq0 hq1
          hRlo hcmp hηlo hηhi hplo hphi hqlo hqhi hL
      · push Not at hcmp
        exact ihR (hR0.trans hlo) hR1 he0 he1 hp0 hp1 hq0 hq1
          hcmp.le hRhi hηlo hηhi hplo hphi hqlo hqhi hR
    · rcases hok with ⟨⟨⟨hlo, hhi⟩, hL⟩, hR⟩
      by_cases hcmp : η ≤ (mid : ℝ) / DR
      · exact ihL hR0 hR1 he0 (hhi.trans he1) hp0 hp1 hq0 hq1
          hRlo hRhi hηlo hcmp hplo hphi hqlo hqhi hL
      · push Not at hcmp
        exact ihR hR0 hR1 (he0.trans hlo) he1 hp0 hp1 hq0 hq1
          hRlo hRhi hcmp.le hηhi hplo hphi hqlo hqhi hR
    · rcases hok with ⟨⟨⟨hlo, hhi⟩, hL⟩, hR⟩
      by_cases hcmp : p ≤ (mid : ℝ) / DR
      · exact ihL hR0 hR1 he0 he1 hp0 (hhi.trans hp1) hq0 hq1
          hRlo hRhi hηlo hηhi hplo hcmp hqlo hqhi hL
      · push Not at hcmp
        exact ihR hR0 hR1 he0 he1 (hp0.trans hlo) hp1 hq0 hq1
          hRlo hRhi hηlo hηhi hcmp.le hphi hqlo hqhi hR
    · rcases hok with ⟨⟨⟨hlo, hhi⟩, hL⟩, hR⟩
      by_cases hcmp : q ≤ (mid : ℝ) / DR
      · exact ihL hR0 hR1 he0 he1 hp0 hp1 hq0 (hhi.trans hq1)
          hRlo hRhi hηlo hηhi hplo hphi hqlo hcmp hL
      · push Not at hcmp
        exact ihR hR0 hR1 he0 he1 hp0 hp1 (hq0.trans hlo) hq1
          hRlo hRhi hηlo hηhi hplo hphi hcmp.le hqhi hR

end

end BoxCert
end Hadwiger4D
