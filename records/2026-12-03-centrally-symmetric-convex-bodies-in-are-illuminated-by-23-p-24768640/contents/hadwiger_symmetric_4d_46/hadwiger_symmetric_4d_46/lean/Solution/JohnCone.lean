import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Order.IntermediateValue

open Set Finset

namespace Hadwiger4D
namespace JohnCone

noncomputable section

/-- The Quadratic John-Cone slope `k_n(R) = (R^2 - (n - 1)) / √(R^2 - 1)` for `n ≥ 3`. -/
def johnConeSlope (n : ℕ) (R : ℝ) : ℝ :=
  (R ^ 2 - ((n : ℝ) - 1)) / Real.sqrt (R ^ 2 - 1)

/-- Strict monotonicity of `k_n(R)` for `R > 1` and `n ≥ 3`, via the algebraic decomposition
`k_n(R) = √(R^2 - 1) - (n - 2) / √(R^2 - 1)`. -/
lemma johnConeSlope_strictMono {n : ℕ} (hn : 3 ≤ n) {R₁ R₂ : ℝ}
    (h1 : 1 < R₁) (h12 : R₁ < R₂) :
    johnConeSlope n R₁ < johnConeSlope n R₂ := by
  have hs1 : 0 < Real.sqrt (R₁ ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
  have hs2 : 0 < Real.sqrt (R₂ ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
  have hs12 : Real.sqrt (R₁ ^ 2 - 1) < Real.sqrt (R₂ ^ 2 - 1) :=
    Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
  have hdecomp : ∀ R : ℝ, 1 < R →
      johnConeSlope n R = Real.sqrt (R ^ 2 - 1) - ((n : ℝ) - 2) / Real.sqrt (R ^ 2 - 1) := by
    intro R hR
    have hs : 0 < Real.sqrt (R ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
    have hsq : Real.sqrt (R ^ 2 - 1) ^ 2 = R ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
    dsimp only [johnConeSlope]
    field_simp [hs.ne']
    nlinarith [hsq]
  rw [hdecomp R₁ h1, hdecomp R₂ (h1.trans h12)]
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hinv : ((n : ℝ) - 2) / Real.sqrt (R₂ ^ 2 - 1) < ((n : ℝ) - 2) / Real.sqrt (R₁ ^ 2 - 1) :=
    div_lt_div_of_pos_left hn2 hs1 hs12
  linarith

lemma johnConeSlope_mono {n : ℕ} (hn : 3 ≤ n) {R₁ R₂ : ℝ}
    (h1 : 1 < R₁) (h12 : R₁ ≤ R₂) :
    johnConeSlope n R₁ ≤ johnConeSlope n R₂ := by
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · exact le_refl _
  · exact (johnConeSlope_strictMono hn h1 hlt).le

/-- Strict convexity of a quadratic `f(z) = A z^2 + B z + C` with `A > 0` on `[lo, hi]`. -/
private lemma quad_le_max_endpoints {A B C lo hi z : ℝ} (hA : 0 < A)
    (hlo : lo ≤ z) (hhi : z ≤ hi) :
    A * z ^ 2 + B * z + C ≤ max (A * lo ^ 2 + B * lo + C) (A * hi ^ 2 + B * hi + C) ∧
    (lo < z → z < hi →
      A * z ^ 2 + B * z + C < max (A * lo ^ 2 + B * lo + C) (A * hi ^ 2 + B * hi + C)) := by
  by_cases hlen : lo = hi
  · subst hlen
    have hz : z = lo := le_antisymm hhi hlo
    subst hz
    exact ⟨by simp, fun h1 _ ↦ absurd h1 (lt_irrefl _)⟩
  · have hlt : lo < hi := lt_of_le_of_ne (hlo.trans hhi) hlen
    have hpos : 0 < hi - lo := sub_pos.mpr hlt
    let t : ℝ := (z - lo) / (hi - lo)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlo) hpos.le
    have ht1 : t ≤ 1 := (div_le_one hpos).mpr (by linarith)
    have hz_eq : z = (1 - t) * lo + t * hi := by
      dsimp only [t]; field_simp [hpos.ne']; ring
    have hident :
        (1 - t) * (A * lo ^ 2 + B * lo + C) + t * (A * hi ^ 2 + B * hi + C) -
        (A * z ^ 2 + B * z + C) = A * t * (1 - t) * (hi - lo) ^ 2 := by
      rw [hz_eq]; ring
    have hmax : (1 - t) * (A * lo ^ 2 + B * lo + C) + t * (A * hi ^ 2 + B * hi + C) ≤
        max (A * lo ^ 2 + B * lo + C) (A * hi ^ 2 + B * hi + C) := by
      have h1 := le_max_left (A * lo ^ 2 + B * lo + C) (A * hi ^ 2 + B * hi + C)
      have h2 := le_max_right (A * lo ^ 2 + B * lo + C) (A * hi ^ 2 + B * hi + C)
      nlinarith
    constructor
    · have hgap : 0 ≤ A * t * (1 - t) * (hi - lo) ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg hA.le ht0) (sub_nonneg.mpr ht1)) (sq_nonneg _)
      linarith
    · intro hlo' hhi'
      have ht0' : 0 < t := div_pos (sub_pos.mpr hlo') hpos
      have ht1' : t < 1 := (div_lt_one hpos).mpr (by linarith)
      have hgap : 0 < A * t * (1 - t) * (hi - lo) ^ 2 :=
        mul_pos (mul_pos (mul_pos hA ht0') (sub_pos.mpr ht1')) (pow_pos hpos 2)
      linarith

/-- Lower circular-arc bound on the John-cone quadratic form
`Q(z, a) = (n - 1) z^2 + ((n - 2)/sR) z a + a^2`. -/
private lemma Q_lower_arc_bound {nr R sR z : ℝ}
    (hn : 3 ≤ nr) (hR_pos : 0 < R) (hsR_pos : 0 < sR) (hsR_sq : sR ^ 2 = R ^ 2 - 1)
    (hz0 : 0 ≤ z) (hzR : z ≤ 1 / R) :
    let Q := fun x₁ x₂ : ℝ ↦ (nr - 1) * x₁ ^ 2 + ((nr - 2) / sR) * x₁ * x₂ + x₂ ^ 2
    Q z (-Real.sqrt (1 - z ^ 2)) ≤ 1 ∧
    (Q z (-Real.sqrt (1 - z ^ 2)) = 1 → z = 0 ∨ z = 1 / R) := by
  intro Q
  have hR_ge1 : 1 ≤ R := by nlinarith [hsR_sq, sq_nonneg sR]
  have hz1 : z ^ 2 ≤ 1 := by
    have h1R : 1 / R ≤ 1 := (div_le_one hR_pos).mpr hR_ge1
    have : z ≤ 1 := hzR.trans h1R
    nlinarith
  have hsq : Real.sqrt (1 - z ^ 2) ^ 2 = 1 - z ^ 2 := Real.sq_sqrt (by linarith)
  have hform : Q z (-Real.sqrt (1 - z ^ 2)) =
      1 + (nr - 2) * z * (z - Real.sqrt (1 - z ^ 2) / sR) := by
    dsimp only [Q]
    have hneg : (-Real.sqrt (1 - z ^ 2)) ^ 2 = 1 - z ^ 2 := by rw [neg_sq, hsq]
    rw [hneg]; ring
  have hle_ratio : z ≤ Real.sqrt (1 - z ^ 2) / sR := by
    rw [le_div_iff₀ hsR_pos]
    have hsq_le : (z * sR) ^ 2 ≤ Real.sqrt (1 - z ^ 2) ^ 2 := by
      rw [mul_pow, hsR_sq, hsq]
      have hzR_mul : z * R ≤ 1 := (le_div_iff₀ hR_pos).mp hzR
      have : z ^ 2 * R ^ 2 ≤ 1 := by nlinarith [mul_nonneg hz0 hR_pos.le]
      linarith
    nlinarith [mul_nonneg hz0 hsR_pos.le, Real.sqrt_nonneg (1 - z ^ 2)]
  rw [hform]
  constructor
  · have h1 : 0 ≤ (nr - 2) * z := mul_nonneg (by linarith) hz0
    have h2 : z - Real.sqrt (1 - z ^ 2) / sR ≤ 0 := sub_nonpos.mpr hle_ratio
    have h3 : (nr - 2) * z * (z - Real.sqrt (1 - z ^ 2) / sR) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h1 h2
    linarith
  · intro heq
    have hprod0 : (nr - 2) * z * (z - Real.sqrt (1 - z ^ 2) / sR) = 0 := by linarith
    rcases mul_eq_zero.mp hprod0 with h1 | h2
    · left; rcases mul_eq_zero.mp h1 with h1' | h1'
      · linarith
      · exact h1'
    · right
      have hzeq : z * sR = Real.sqrt (1 - z ^ 2) := by
        rw [congrArg (· * sR) (sub_eq_zero.mp h2), div_mul_cancel₀ _ hsR_pos.ne']
      have hsq_eq : (z * sR) ^ 2 = 1 - z ^ 2 := by rw [hzeq, hsq]
      rw [mul_pow, hsR_sq] at hsq_eq
      have hR2z2 : (z * R) ^ 2 = 1 ^ 2 := by
        calc (z * R) ^ 2 = z ^ 2 * (R ^ 2 - 1) + z ^ 2 := by ring
          _ = (1 - z ^ 2) + z ^ 2 := by rw [hsq_eq]
          _ = 1 ^ 2 := by ring
      have hzR_eq : z * R = 1 :=
        (sq_eq_sq₀ (mul_nonneg hz0 hR_pos.le) zero_le_one).mp hR2z2
      exact eq_div_of_mul_eq hR_pos.ne' hzR_eq

/-- Pure scalar feasible-region bound for the Quadratic John-Cone form:
if `t + k_n(R) * r > R` with `r ≥ 1`, then every feasible `(α, a)` satisfies `Q(α, a) ≤ 1`,
with equality only at `α = 0` or `(1/R, -sR/R)`. -/
private lemma Q_feasible_bound {nr R sR t r α a : ℝ}
    (hn : 3 ≤ nr) (hR_pos : 0 < R) (hR2_gt : nr - 1 < R ^ 2)
    (hsR_pos : 0 < sR) (hsR_sq : sR ^ 2 = R ^ 2 - 1)
    (hr_ge1 : 1 ≤ r)
    (hcontra : R < t + ((R ^ 2 - (nr - 1)) / sR) * r)
    (hα0 : 0 ≤ α) (hαR : α ≤ 1 / R) (hαa_sq : α ^ 2 + a ^ 2 ≤ 1)
    (hlin : α * t + a * r ≤ 1) :
    let Q := fun x₁ x₂ : ℝ ↦ (nr - 1) * x₁ ^ 2 + ((nr - 2) / sR) * x₁ * x₂ + x₂ ^ 2
    Q α a ≤ 1 ∧ (Q α a = 1 → α = 0 ∨ (α = 1 / R ∧ a = -sR / R)) := by
  intro Q
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr_ge1
  have hR2m1_pos : 0 < R ^ 2 - 1 := by linarith
  let k : ℝ := (R ^ 2 - (nr - 1)) / sR
  let g : ℝ → ℝ := fun z ↦ Q z ((1 - z * t) / r)
  let Ag : ℝ := (nr - 1) - ((nr - 2) / sR) * (t / r) + (t / r) ^ 2
  let Bg : ℝ := ((nr - 2) / sR) * (1 / r) - 2 * t / r ^ 2
  let Cg : ℝ := 1 / r ^ 2
  have hg_eq : ∀ z, g z = Ag * z ^ 2 + Bg * z + Cg := fun z ↦ by
    dsimp only [g, Q, Ag, Bg, Cg]; field_simp [hr_pos.ne', hsR_pos.ne']; ring
  have hAg_pos : 0 < Ag := by
    have hcomp : Ag = (t / r - (nr - 2) / (2 * sR)) ^ 2 +
        ((nr - 1) - (nr - 2) ^ 2 / (4 * (R ^ 2 - 1))) := by
      dsimp only [Ag]; field_simp [hsR_pos.ne', hR2m1_pos.ne']; rw [← hsR_sq]; ring
    have hfrac : (nr - 2) ^ 2 / (4 * (R ^ 2 - 1)) < (nr - 2) / 4 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    rw [hcomp]
    have hsq0 : 0 ≤ (t / r - (nr - 2) / (2 * sR)) ^ 2 := sq_nonneg _
    linarith
  have hg0 : g 0 ≤ 1 := by
    rw [hg_eq 0]; simp only [Cg, mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add]
    rw [div_le_one (pow_pos hr_pos 2)]; nlinarith
  have hα1 : α ^ 2 ≤ 1 := by nlinarith [sq_nonneg a]
  let alo : ℝ := -Real.sqrt (1 - α ^ 2)
  let ahi : ℝ := (1 - α * t) / r
  have ha_lo : alo ≤ a := by
    have : a ^ 2 ≤ Real.sqrt (1 - α ^ 2) ^ 2 := by
      rw [Real.sq_sqrt (by linarith)]; linarith
    nlinarith [Real.sqrt_nonneg (1 - α ^ 2)]
  have ha_hi : a ≤ ahi := by
    dsimp only [ahi]; rw [le_div_iff₀ hr_pos]; linarith
  have hQlo_s := Q_lower_arc_bound hn hR_pos hsR_pos hsR_sq hα0 hαR
  have hg_s : g α ≤ 1 ∧ (0 < α → g α = 1 → α = 1 / R ∧ ahi = -sR / R) := by
    by_cases hα_zero : α = 0
    · rw [hα_zero]; exact ⟨hg0, fun h _ ↦ absurd h (lt_irrefl _)⟩
    · have hα_pos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hα_zero)
      let w_end : ℝ := (1 - (1 / R) * t) / r
      let wm : ℝ := -sR / R
      let wp : ℝ := k / R
      by_cases hrend : wm ≤ w_end
      · have hw_lt : w_end < wp := by
          dsimp only [w_end, wp, k]
          rw [div_lt_div_iff₀ hr_pos hR_pos]
          have h1 : (1 - 1 / R * t) * R = R - t := by field_simp [hR_pos.ne']
          linarith
        have hfact : g (1 / R) - 1 = (w_end - wm) * (w_end - wp) := by
          dsimp only [g, Q, w_end, wm, wp, k]
          field_simp [hR_pos.ne', hsR_pos.ne', hr_pos.ne']
          have hR2 : R ^ 2 = sR ^ 2 + 1 := by linarith [hsR_sq]
          rw [hR2]; ring
        have hgR_le : g (1 / R) ≤ 1 := by
          have : (w_end - wm) * (w_end - wp) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hrend) (sub_nonpos.mpr hw_lt.le)
          linarith
        have hconv := quad_le_max_endpoints (A := Ag) (B := Bg) (C := Cg) hAg_pos hα0 hαR
        rw [← hg_eq α, ← hg_eq 0, ← hg_eq (1 / R)] at hconv
        refine ⟨hconv.1.trans (max_le hg0 hgR_le), fun _ hgeq ↦ ?_⟩
        have hα_eqR : α = 1 / R := by
          by_contra hneR
          have hltR : α < 1 / R := lt_of_le_of_ne hαR hneR
          have hstrict := hconv.2 hα_pos hltR
          linarith [max_le hg0 hgR_le]
        refine ⟨hα_eqR, ?_⟩
        have hweq : ahi = w_end := by dsimp only [ahi, w_end]; rw [hα_eqR]
        rw [hweq]
        have hgR_eq1 : g (1 / R) = 1 := by rw [← hα_eqR]; exact hgeq
        have hmul0 : (w_end - wm) * (w_end - wp) = 0 := by linarith
        rcases mul_eq_zero.mp hmul0 with h1 | h2
        · exact sub_eq_zero.mp h1
        · linarith
      · push Not at hrend
        let h : ℝ → ℝ := fun z ↦ (1 - z * t) / r + Real.sqrt (1 - z ^ 2)
        have hh_cont : ContinuousOn h (Icc α (1 / R)) :=
          Continuous.continuousOn (by fun_prop)
        have hh_lo : 0 ≤ h α := by
          dsimp only [h]; change 0 ≤ ahi + Real.sqrt (1 - α ^ 2); linarith [ha_lo, ha_hi]
        have hh_hi : h (1 / R) < 0 := by
          dsimp only [h]
          have hsqR : Real.sqrt (1 - (1 / R) ^ 2) = sR / R := by
            have h1 : 1 - (1 / R) ^ 2 = (sR / R) ^ 2 := by
              rw [div_pow, div_pow, hsR_sq]; field_simp [hR_pos.ne']
            rw [h1, Real.sqrt_sq (div_nonneg hsR_pos.le hR_pos.le)]
          rw [hsqR]; dsimp only [w_end, wm] at hrend
          rw [neg_div] at hrend; linarith
        obtain ⟨αm, ⟨hα_le_m, hαm_le_R⟩, hαm_zero⟩ :=
          intermediate_value_Icc' hαR hh_cont ⟨hh_hi.le, hh_lo⟩
        have hαm_lt_R : αm < 1 / R := lt_of_le_of_ne hαm_le_R fun heq ↦ by
          rw [heq] at hαm_zero; linarith
        have hαm_pos : 0 < αm := lt_of_lt_of_le hα_pos hα_le_m
        have hgm_eq : g αm = Q αm (-Real.sqrt (1 - αm ^ 2)) := by
          dsimp only [g]; congr 1; dsimp only [h] at hαm_zero; linarith
        have hQlo_m := Q_lower_arc_bound hn hR_pos hsR_pos hsR_sq hαm_pos.le hαm_le_R
        have hgm_lt : g αm < 1 := by
          rw [hgm_eq]
          refine lt_of_le_of_ne hQlo_m.1 fun heq ↦ ?_
          rcases hQlo_m.2 heq with h0 | hR' <;> linarith
        have hconv := quad_le_max_endpoints (A := Ag) (B := Bg) (C := Cg) hAg_pos hα0 hα_le_m
        rw [← hg_eq α, ← hg_eq 0, ← hg_eq αm] at hconv
        have hstrict : g α < 1 := by
          by_cases hm_eq : α = αm
          · rwa [hm_eq]
          · exact (hconv.2 hα_pos (lt_of_le_of_ne hα_le_m hm_eq)).trans_le (max_le hg0 hgm_lt.le)
        exact ⟨hstrict.le, fun _ heq ↦ absurd heq hstrict.ne⟩
  have hQa := quad_le_max_endpoints (A := 1) (B := ((nr - 2) / sR) * α)
    (C := (nr - 1) * α ^ 2) one_pos ha_lo ha_hi
  have hQform : ∀ z, 1 * z ^ 2 + ((nr - 2) / sR) * α * z + (nr - 1) * α ^ 2 = Q α z :=
    fun z ↦ by dsimp only [Q]; ring
  rw [hQform a, hQform alo, hQform ahi] at hQa
  have hQahi_eq : Q α ahi = g α := rfl
  rw [hQahi_eq] at hQa
  refine ⟨hQa.1.trans (max_le hQlo_s.1 hg_s.1), fun hQeq ↦ ?_⟩
  by_cases hα_zero : α = 0
  · exact Or.inl hα_zero
  · right
    have hα_pos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hα_zero)
    have hend : a = alo ∨ a = ahi := by
      by_contra hneither
      push Not at hneither
      have hstrict := hQa.2 (lt_of_le_of_ne ha_lo (Ne.symm hneither.1))
        (lt_of_le_of_ne ha_hi hneither.2)
      linarith [max_le hQlo_s.1 hg_s.1]
    rcases hend with rfl | rfl
    · rcases hQlo_s.2 hQeq with h0 | hR'
      · exact absurd h0 hα_zero
      · refine ⟨hR', ?_⟩
        dsimp only [alo]; rw [hR']
        have h1 : 1 - (1 / R) ^ 2 = (sR / R) ^ 2 := by
          rw [div_pow, div_pow, hsR_sq]; field_simp [hR_pos.ne']
        rw [h1, Real.sqrt_sq (div_nonneg hsR_pos.le hR_pos.le)]; ring
    · exact hg_s.2 hα_pos hQeq

/-- **General-`n` Quadratic John-Cone Outer Bound (`n ≥ 3`)**:
Lemma 3 of `PROOF.md` (`n = 4`) and Lemma 2 of `PROOF_5D.md` (all `n ≥ 3`). -/
theorem quadratic_john_cone_bound_nd
    (n : ℕ) (hn : 3 ≤ n)
    (m : ℕ) (v : Fin m → EuclideanSpace ℝ (Fin n)) (c : Fin m → ℝ)
    (hv_norm : ∀ s : Fin m, ‖v s‖ = 1)
    (hc_pos : ∀ s : Fin m, 0 < c s)
    (hc_sum : ∑ s : Fin m, c s = (n : ℝ))
    (hdecomp : ∀ x y : EuclideanSpace ℝ (Fin n),
      inner ℝ x y = ∑ s : Fin m, c s * inner ℝ (v s) x * inner ℝ (v s) y)
    (R : ℝ) (hR : Real.sqrt ((n : ℝ) - 1) < R)
    (e : EuclideanSpace ℝ (Fin n)) (he_norm : ‖e‖ = 1)
    (he_mem : ∀ s : Fin m, |inner ℝ (v s) (R • e)| ≤ 1)
    (x : EuclideanSpace ℝ (Fin n))
    (hx_mem : ∀ s : Fin m, |inner ℝ (v s) x| ≤ 1)
    (hx_perp : 1 ≤ ‖x - (inner ℝ e x) • e‖) :
    |inner ℝ e x| +
      ((R ^ 2 - ((n : ℝ) - 1)) / Real.sqrt (R ^ 2 - 1)) * ‖x - (inner ℝ e x) • e‖ ≤ R := by
  have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hR_pos : 0 < R := lt_of_le_of_lt (Real.sqrt_nonneg _) hR
  have hR2_gt : (n : ℝ) - 1 < R ^ 2 := by
    have h1 : Real.sqrt ((n : ℝ) - 1) ^ 2 < R ^ 2 :=
      pow_lt_pow_left₀ hR (Real.sqrt_nonneg _) (by norm_num)
    rwa [Real.sq_sqrt (by linarith)] at h1
  let sR : ℝ := Real.sqrt (R ^ 2 - 1)
  have hsR_pos : 0 < sR := Real.sqrt_pos.mpr (by linarith)
  have hsR_sq : sR ^ 2 = R ^ 2 - 1 := Real.sq_sqrt (by linarith)
  let k : ℝ := (R ^ 2 - ((n : ℝ) - 1)) / sR
  suffices hpos_case : ∀ y : EuclideanSpace ℝ (Fin n),
      (∀ s : Fin m, |inner ℝ (v s) y| ≤ 1) →
      1 ≤ ‖y - (inner ℝ e y) • e‖ →
      0 ≤ inner ℝ e y →
      inner ℝ e y + k * ‖y - (inner ℝ e y) • e‖ ≤ R by
    by_cases hsign : 0 ≤ inner ℝ e x
    · rw [abs_of_nonneg hsign]; exact hpos_case x hx_mem hx_perp hsign
    · push Not at hsign
      rw [abs_of_neg hsign]
      have hneg_mem : ∀ s : Fin m, |inner ℝ (v s) (-x)| ≤ 1 := fun s ↦ by
        rw [inner_neg_right, abs_neg]; exact hx_mem s
      have hneg_perp : ‖-x - (inner ℝ e (-x)) • e‖ = ‖x - (inner ℝ e x) • e‖ := by
        rw [inner_neg_right, neg_smul, sub_neg_eq_add]
        have heq : -x + inner ℝ e x • e = -(x - inner ℝ e x • e) := by abel
        rw [heq, norm_neg]
      have hres := hpos_case (-x) hneg_mem (by rwa [hneg_perp]) (by rw [inner_neg_right]; linarith)
      rw [hneg_perp, inner_neg_right] at hres
      exact hres
  intro y hy_mem hy_perp _
  by_contra hcontra
  push Not at hcontra
  let t : ℝ := inner ℝ e y
  let y_perp : EuclideanSpace ℝ (Fin n) := y - t • e
  let r : ℝ := ‖y_perp‖
  have hr_ge1 : 1 ≤ r := hy_perp
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr_ge1
  let u : EuclideanSpace ℝ (Fin n) := r⁻¹ • y_perp
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos), inv_mul_cancel₀ hr_pos.ne']
  have heu : inner ℝ e u = 0 := by
    dsimp only [u, y_perp, t]
    rw [inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he_norm]
    ring
  have hy_eq : y = t • e + r • u := by
    dsimp only [u, y_perp]
    rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul, add_sub_cancel]
  let w : Fin m → EuclideanSpace ℝ (Fin n) := fun s ↦
    if 0 ≤ inner ℝ (v s) e then v s else -v s
  let α : Fin m → ℝ := fun s ↦ inner ℝ (w s) e
  let a : Fin m → ℝ := fun s ↦ inner ℝ (w s) u
  have hw_norm : ∀ s, ‖w s‖ = 1 := fun s ↦ by
    dsimp only [w]; split_ifs
    · exact hv_norm s
    · rw [norm_neg]; exact hv_norm s
  have hα_nonneg : ∀ s, 0 ≤ α s := fun s ↦ by
    dsimp only [α, w]; split_ifs with h
    · exact h
    · rw [inner_neg_left]; linarith
  have hα_le : ∀ s, α s ≤ 1 / R := fun s ↦ by
    have h1 : |inner ℝ (w s) (R • e)| ≤ 1 := by
      dsimp only [w]; split_ifs
      · exact he_mem s
      · rw [inner_neg_left, abs_neg]; exact he_mem s
    rw [inner_smul_right, abs_mul, abs_of_pos hR_pos, abs_of_nonneg (hα_nonneg s)] at h1
    rw [le_div_iff₀ hR_pos]; linarith
  have hαa_sq : ∀ s, (α s) ^ 2 + (a s) ^ 2 ≤ 1 := fun s ↦ by
    have h0 : 0 ≤ ‖w s - (α s) • e - (a s) • u‖ ^ 2 := sq_nonneg _
    have hexp : ‖w s - (α s) • e - (a s) • u‖ ^ 2 = 1 - (α s) ^ 2 - (a s) ^ 2 := by
      rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc]
      rw [norm_add_sq_real, norm_add_sq_real, norm_neg, norm_neg, norm_smul, norm_smul,
          Real.norm_eq_abs, Real.norm_eq_abs, hw_norm s, he_norm, hu_norm]
      simp only [inner_add_right, inner_neg_right, inner_neg_left, inner_smul_right,
        inner_smul_left, RCLike.conj_to_real, heu]
      change 1 ^ 2 + 2 * (-(α s * α s) + -(a s * a s)) +
        ((|α s| * 1) ^ 2 + 2 * -(a s * -(α s * 0)) + (|a s| * 1) ^ 2) = 1 - (α s) ^ 2 - (a s) ^ 2
      rw [mul_one, mul_one, sq_abs, sq_abs]; ring
    linarith
  have hlin_le : ∀ s, α s * t + a s * r ≤ 1 := fun s ↦ by
    have h1 : inner ℝ (w s) y ≤ 1 := by
      have habs : |inner ℝ (w s) y| ≤ 1 := by
        dsimp only [w]; split_ifs
        · exact hy_mem s
        · rw [inner_neg_left, abs_neg]; exact hy_mem s
      exact (abs_le.mp habs).2
    have h2 : inner ℝ (w s) y = α s * t + a s * r := by
      rw [hy_eq, inner_add_right, inner_smul_right, inner_smul_right]
      change t * α s + r * a s = α s * t + a s * r; ring
    linarith
  have hw_prod : ∀ s (z₁ z₂ : EuclideanSpace ℝ (Fin n)),
      inner ℝ (w s) z₁ * inner ℝ (w s) z₂ = inner ℝ (v s) z₁ * inner ℝ (v s) z₂ := by
    intro s z₁ z₂; dsimp only [w]; split_ifs
    · rfl
    · rw [inner_neg_left, inner_neg_left, neg_mul_neg]
  have hmom_α : ∑ s : Fin m, c s * (α s) ^ 2 = 1 := by
    have h := hdecomp e e
    rw [real_inner_self_eq_norm_sq, he_norm, one_pow] at h
    rw [h]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [mul_assoc, sq, hw_prod s e e]
  have hmom_αa : ∑ s : Fin m, c s * α s * a s = 0 := by
    have h := hdecomp e u
    rw [heu] at h
    rw [h]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [mul_assoc, mul_assoc, hw_prod s e u]
  have hmom_a : ∑ s : Fin m, c s * (a s) ^ 2 = 1 := by
    have h := hdecomp u u
    rw [real_inner_self_eq_norm_sq, hu_norm, one_pow] at h
    rw [h]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [mul_assoc, sq, hw_prod s u u]
  let Q : ℝ → ℝ → ℝ := fun x₁ x₂ ↦
    ((n : ℝ) - 1) * x₁ ^ 2 + (((n : ℝ) - 2) / sR) * x₁ * x₂ + x₂ ^ 2
  have hsumQ : ∑ s : Fin m, c s * (1 - Q (α s) (a s)) = 0 := by
    have hQ : ∑ s : Fin m, c s * Q (α s) (a s) = (n : ℝ) := by
      have hexp : ∀ s, c s * Q (α s) (a s) =
          ((n : ℝ) - 1) * (c s * (α s) ^ 2) +
          (((n : ℝ) - 2) / sR) * (c s * α s * a s) +
          (c s * (a s) ^ 2) := fun s ↦ by dsimp only [Q]; ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hmom_α, hmom_αa, hmom_a]; ring
    have hsub : ∑ s : Fin m, c s * (1 - Q (α s) (a s)) =
        (∑ s : Fin m, c s) - ∑ s : Fin m, c s * Q (α s) (a s) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hsub, hc_sum, hQ, sub_self]
  have hpoint : ∀ s : Fin m, Q (α s) (a s) ≤ 1 ∧
      (Q (α s) (a s) = 1 → α s = 0 ∨ (α s = 1 / R ∧ a s = -sR / R)) := fun s ↦
    Q_feasible_bound hn_real hR_pos hR2_gt hsR_pos hsR_sq hr_ge1 hcontra
      (hα_nonneg s) (hα_le s) (hαa_sq s) (hlin_le s)
  have hQ_all_one : ∀ s : Fin m, Q (α s) (a s) = 1 := by
    intro s
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin m)), 0 ≤ c j * (1 - Q (α j) (a j)) :=
      fun j _ ↦ mul_nonneg (hc_pos j).le (sub_nonneg.mpr (hpoint j).1)
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsumQ s (Finset.mem_univ s)
    rcases mul_eq_zero.mp hzero with hc0 | h1Q
    · exact absurd hc0 (hc_pos s).ne'
    · linarith
  have hterm_le : ∀ s : Fin m, c s * α s * a s ≤ 0 := by
    intro s
    rcases (hpoint s).2 (hQ_all_one s) with h0 | ⟨hR', ha'⟩
    · rw [h0, mul_zero, zero_mul]
    · rw [hR', ha']
      have hpos_prod : 0 < c s * (sR / R ^ 2) :=
        mul_pos (hc_pos s) (div_pos hsR_pos (pow_pos hR_pos 2))
      have heq : c s * (1 / R) * (-sR / R) = -(c s * (sR / R ^ 2)) := by ring
      linarith
  have hex_pos : ∃ s₀ : Fin m, α s₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsum0 : ∑ s : Fin m, c s * (α s) ^ 2 = 0 :=
      Finset.sum_eq_zero fun s _ ↦ by rw [hall s]; ring
    linarith [hmom_α]
  obtain ⟨s₀, hs₀⟩ := hex_pos
  have hs₀_neg : c s₀ * α s₀ * a s₀ < 0 := by
    rcases (hpoint s₀).2 (hQ_all_one s₀) with h0 | ⟨hR', ha'⟩
    · exact absurd h0 hs₀
    · rw [hR', ha']
      have h1 : 0 < c s₀ * (sR / R ^ 2) :=
        mul_pos (hc_pos s₀) (div_pos hsR_pos (pow_pos hR_pos 2))
      have heq : c s₀ * (1 / R) * (-sR / R) = -(c s₀ * (sR / R ^ 2)) := by ring
      linarith
  have hsum_neg : ∑ s : Fin m, c s * α s * a s < 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s₀)]
    have hrest : ∑ s ∈ (Finset.univ : Finset (Fin m)).erase s₀, c s * α s * a s ≤ 0 :=
      Finset.sum_nonpos fun s _ ↦ hterm_le s
    linarith
  linarith [hmom_αa]

end

end JohnCone
end Hadwiger4D
