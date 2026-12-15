import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Gauge
import Solution.Basic

open Set Metric
open scoped Topology Pointwise

namespace Hadwiger4D
namespace Spindle

noncomputable section

/-- The `n`-dimensional spindle `S_R(e) = conv(B_2^n ∪ {± R • e})` along a unit axis `e`. -/
def spindle {n : ℕ} (R : ℝ) (e : Rn n) : Set (Rn n) :=
  convexHull ℝ (Metric.closedBall (0 : Rn n) 1 ∪ {R • e, -(R • e)})

lemma convex_spindle {n : ℕ} (R : ℝ) (e : Rn n) : Convex ℝ (spindle R e) :=
  convex_convexHull ℝ _

lemma closedBall_subset_spindle {n : ℕ} (R : ℝ) (e : Rn n) :
    Metric.closedBall (0 : Rn n) 1 ⊆ spindle R e :=
  (subset_union_left).trans (subset_convexHull ℝ _)

lemma ball_subset_interior_spindle {n : ℕ} (R : ℝ) (e : Rn n) :
    Metric.ball (0 : Rn n) 1 ⊆ interior (spindle R e) :=
  interior_maximal (Metric.ball_subset_closedBall.trans (closedBall_subset_spindle R e)) isOpen_ball

lemma zero_mem_interior_spindle {n : ℕ} (R : ℝ) (e : Rn n) :
    (0 : Rn n) ∈ interior (spindle R e) :=
  ball_subset_interior_spindle R e (Metric.mem_ball_self zero_lt_one)

lemma pos_pole_mem_spindle {n : ℕ} (R : ℝ) (e : Rn n) : R • e ∈ spindle R e :=
  subset_convexHull ℝ _ (Or.inr (Or.inl rfl))

lemma neg_pole_mem_spindle {n : ℕ} (R : ℝ) (e : Rn n) : -(R • e) ∈ spindle R e :=
  subset_convexHull ℝ _ (Or.inr (Or.inr rfl))

lemma spindle_subset_of_convex {n : ℕ} {K : Set (Rn n)} {R : ℝ} {e : Rn n}
    (hK_conv : Convex ℝ K) (hB : Metric.closedBall (0 : Rn n) 1 ⊆ K)
    (hpos : R • e ∈ K) (hneg : -(R • e) ∈ K) :
    spindle R e ⊆ K := by
  refine convexHull_min ?_ hK_conv
  rintro x (hx | rfl | rfl)
  · exact hB hx
  · exact hpos
  · exact hneg

/-- **Zero-Square-Root Convex-Combination Criterion for `interior (spindle R e)`**:
If `θ ∈ (-1, 1)` and `‖p - (θ * R) • e‖^2 < (1 - |θ|)^2`, then `p ∈ interior (spindle R e)`.
This is algebraically exact (equivalent to `μ_{S_R}(p) < 1`) and requires zero square roots. -/
theorem mem_interior_spindle_of_theta {n : ℕ} {R θ : ℝ} {e p : Rn n}
    (hθ_lo : -1 < θ) (hθ_hi : θ < 1)
    (hdist : ‖p - (θ * R) • e‖ ^ 2 < (1 - |θ|) ^ 2) :
    p ∈ interior (spindle R e) := by
  have habs_lt : |θ| < 1 := abs_lt.mpr ⟨hθ_lo, hθ_hi⟩
  have h1m_pos : 0 < 1 - |θ| := sub_pos.mpr habs_lt
  have h1m_le : 1 - |θ| ≤ 1 := by linarith [abs_nonneg θ]
  let pole : Rn n := if 0 ≤ θ then R • e else -(R • e)
  have hpole_mem : pole ∈ spindle R e := by
    dsimp only [pole]; split_ifs
    · exact pos_pole_mem_spindle R e
    · exact neg_pole_mem_spindle R e
  have hpole_eq : |θ| • pole = (θ * R) • e := by
    dsimp only [pole]; split_ifs with h
    · rw [abs_of_nonneg h, smul_smul]
    · push Not at h
      rw [abs_of_neg h, smul_neg, neg_smul, neg_neg, smul_smul]
  let w : Rn n := (1 - |θ|)⁻¹ • (p - (θ * R) • e)
  have hw_ball : w ∈ Metric.ball (0 : Rn n) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    have hnorm_lt : ‖p - (θ * R) • e‖ < 1 - |θ| := by
      nlinarith [norm_nonneg (p - (θ * R) • e), h1m_pos]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h1m_pos)]
    rw [inv_mul_lt_iff₀ h1m_pos, mul_one]
    exact hnorm_lt
  have hw_int : w ∈ interior (spindle R e) := ball_subset_interior_spindle R e hw_ball
  have hp_eq : (1 - (1 - |θ|)) • pole + (1 - |θ|) • w = p := by
    rw [sub_sub_cancel, hpole_eq]
    dsimp only [w]
    rw [smul_smul, mul_inv_cancel₀ h1m_pos.ne', one_smul, add_sub_cancel]
  rw [← hp_eq]
  exact convex_interior_segment_of_mem (convex_spindle R e) hw_int hpole_mem h1m_pos h1m_le

/-- Inward scaling `c • p` (`0 < c ≤ 1`) preserves `interior (spindle R e)`. -/
lemma smul_mem_interior_spindle_of_le_one {n : ℕ} {R c : ℝ} {e p : Rn n}
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hp : p ∈ interior (spindle R e)) :
    c • p ∈ interior (spindle R e) := by
  have h0 : (0 : Rn n) ∈ spindle R e := interior_subset (zero_mem_interior_spindle R e)
  have hcombo := convex_interior_segment_of_mem (convex_spindle R e) hp h0 hc0 hc1
  rwa [smul_zero, zero_add] at hcombo

/-- Any orthogonal isometry fixing `e` preserves `spindle R e` and its interior. -/
lemma isometry_mem_interior_spindle {n : ℕ} {R : ℝ} {e p : Rn n}
    (Q : Rn n ≃ₗᵢ[ℝ] Rn n) (hQe : Q e = e) (hp : p ∈ interior (spindle R e)) :
    Q p ∈ interior (spindle R e) := by
  have himg : Q '' spindle R e = spindle R e := by
    dsimp only [spindle]
    change Q.toLinearMap '' convexHull ℝ (Metric.closedBall (0 : Rn n) 1 ∪ {R • e, -(R • e)}) = _
    rw [LinearMap.image_convexHull Q.toLinearMap]
    congr 1
    ext y
    simp only [mem_image, mem_union, mem_closedBall, dist_zero_right, mem_insert_iff,
      mem_singleton_iff]
    constructor
    · rintro ⟨x, hx | rfl | rfl, rfl⟩
      · left; change ‖Q x‖ ≤ 1; rwa [Q.norm_map]
      · right; left; change Q (R • e) = R • e; rw [map_smul, hQe]
      · right; right; change Q (-(R • e)) = -(R • e); rw [map_neg, map_smul, hQe]
    · rintro (hy | rfl | rfl)
      · exact ⟨Q.symm y, Or.inl (by rwa [Q.symm.norm_map]), Q.apply_symm_apply y⟩
      · exact ⟨R • e, Or.inr (Or.inl rfl), by change Q (R • e) = R • e; rw [map_smul, hQe]⟩
      · exact ⟨-(R • e), Or.inr (Or.inr rfl), by change Q (-(R • e)) = -(R • e); rw [map_neg, map_smul, hQe]⟩
  have hint : Q '' interior (spindle R e) = interior (spindle R e) := by
    change Q.toHomeomorph '' interior (spindle R e) = interior (spindle R e)
    rw [Q.toHomeomorph.image_interior]
    exact congrArg interior himg
  rw [← hint]
  exact ⟨p, hp, rfl⟩

/-- **Explicit Spindle Gauge Formula (Lemma 2 of `PROOF.md`)**:
For `R ≥ 1` and unit vector `e : Rn n`, the Minkowski gauge of `S_R(e)` is
`μ_{S_R}(p) = ‖p‖` if `√(R^2 - 1) |⟨e, p⟩| ≤ ‖p_⊥‖`, and
`(|⟨e, p⟩| + √(R^2 - 1) ‖p_⊥‖) / R` otherwise. -/
theorem spindle_gauge_explicit {n : ℕ} {R : ℝ} (hR : 1 ≤ R)
    {e : Rn n} (he : ‖e‖ = 1) (p : Rn n) :
    let p1 := |inner ℝ e p|
    let pp := ‖p - (inner ℝ e p) • e‖
    let sR := Real.sqrt (R ^ 2 - 1)
    gauge (spindle R e) p =
      if sR * p1 ≤ pp then ‖p‖ else (p1 + sR * pp) / R := by
  intro p1 pp sR
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hsR_nonneg : 0 ≤ sR := Real.sqrt_nonneg _
  have hsR_sq : sR ^ 2 = R ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  let μ : Rn n → ℝ := fun z ↦
    let z1 := |inner ℝ e z|
    let zp := ‖z - (inner ℝ e z) • e‖
    if sR * z1 ≤ zp then ‖z‖ else (z1 + sR * zp) / R
  have hpyth : ∀ z : Rn n, ‖z‖ ^ 2 = |inner ℝ e z| ^ 2 + ‖z - (inner ℝ e z) • e‖ ^ 2 := by
    intro z
    have horth : inner ℝ ((inner ℝ e z) • e) (z - (inner ℝ e z) • e) = 0 := by
      rw [inner_smul_left, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he]
      simp
    have hz_eq : z = (inner ℝ e z) • e + (z - (inner ℝ e z) • e) := by abel
    conv_lhs => rw [hz_eq]
    rw [norm_add_sq_real, horth, norm_smul, Real.norm_eq_abs, he, mul_one]; ring
  have hμ_nonneg : ∀ z, 0 ≤ μ z := fun z ↦ by
    dsimp only [μ]; split_ifs
    · exact norm_nonneg z
    · positivity
  have hμ_hom : ∀ (c : ℝ), 0 ≤ c → ∀ z, μ (c • z) = c * μ z := by
    intro c hc z
    have h1 : |inner ℝ e (c • z)| = c * |inner ℝ e z| := by
      rw [inner_smul_right, abs_mul, abs_of_nonneg hc]
    have h2 : ‖c • z - inner ℝ e (c • z) • e‖ = c * ‖z - inner ℝ e z • e‖ := by
      rw [inner_smul_right, mul_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
    dsimp only [μ]
    rw [h1, h2, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · simp
    · have hiff : sR * (c * |inner ℝ e z|) ≤ c * ‖z - inner ℝ e z • e‖ ↔
          sR * |inner ℝ e z| ≤ ‖z - inner ℝ e z • e‖ := by
        have heq : sR * (c * |inner ℝ e z|) = c * (sR * |inner ℝ e z|) := by ring
        rw [heq, mul_le_mul_iff_right₀ hc_pos]
      by_cases hA : sR * |inner ℝ e z| ≤ ‖z - inner ℝ e z • e‖
      · rw [if_pos (hiff.mpr hA), if_pos hA]
      · rw [if_neg (mt hiff.mp hA), if_neg hA]; ring
  -- Key characterization: `z ∈ spindle R e ↔ μ z ≤ 1`.
  have hmem_iff : ∀ z : Rn n, z ∈ spindle R e ↔ μ z ≤ 1 := by
    intro z
    constructor
    · -- `⊆`: show `{z | ∀ t ∈ [0, 1/R], |⟨e, z⟩| * t + ‖z_⊥‖ * √(1 - t^2) ≤ 1}` is convex and contains generators.
      let C : Set (Rn n) := {y : Rn n | ∀ t : ℝ, 0 ≤ t → t ≤ 1 / R →
        |inner ℝ e y| * t + ‖y - (inner ℝ e y) • e‖ * Real.sqrt (1 - t ^ 2) ≤ 1}
      have hC_conv : Convex ℝ C := by
        intro x hx y hy a b ha hb hab t ht0 htR
        have h1 : |inner ℝ e (a • x + b • y)| ≤ a * |inner ℝ e x| + b * |inner ℝ e y| := by
          rw [inner_add_right, inner_smul_right, inner_smul_right]
          calc |a * inner ℝ e x + b * inner ℝ e y|
              ≤ |a * inner ℝ e x| + |b * inner ℝ e y| := abs_add_le _ _
            _ = a * |inner ℝ e x| + b * |inner ℝ e y| := by
                rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        have h2 : ‖(a • x + b • y) - inner ℝ e (a • x + b • y) • e‖ ≤
            a * ‖x - inner ℝ e x • e‖ + b * ‖y - inner ℝ e y • e‖ := by
          have heq : (a • x + b • y) - inner ℝ e (a • x + b • y) • e =
              a • (x - inner ℝ e x • e) + b • (y - inner ℝ e y • e) := by
            rw [inner_add_right, inner_smul_right, inner_smul_right, add_smul, smul_sub, smul_sub,
              mul_smul, mul_smul]; abel
          rw [heq]
          calc ‖a • (x - inner ℝ e x • e) + b • (y - inner ℝ e y • e)‖
              ≤ ‖a • (x - inner ℝ e x • e)‖ + ‖b • (y - inner ℝ e y • e)‖ := norm_add_le _ _
            _ = a * ‖x - inner ℝ e x • e‖ + b * ‖y - inner ℝ e y • e‖ := by
                rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                  abs_of_nonneg ha, abs_of_nonneg hb]
        have hx' := hx t ht0 htR
        have hy' := hy t ht0 htR
        have hsq_nn : 0 ≤ Real.sqrt (1 - t ^ 2) := Real.sqrt_nonneg _
        nlinarith
      have hsp_sub : spindle R e ⊆ C := by
        refine spindle_subset_of_convex hC_conv ?_ ?_ ?_
        · intro y hy t ht0 htR
          rw [Metric.mem_closedBall, dist_zero_right] at hy
          have ht1 : t ≤ 1 := htR.trans ((div_le_one hR_pos).mpr hR)
          have hsqt : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by nlinarith)
          have hcs : (|inner ℝ e y| * t + ‖y - inner ℝ e y • e‖ * Real.sqrt (1 - t ^ 2)) ^ 2 ≤
              (|inner ℝ e y| ^ 2 + ‖y - inner ℝ e y • e‖ ^ 2) *
                (t ^ 2 + Real.sqrt (1 - t ^ 2) ^ 2) := by
            nlinarith [sq_nonneg (|inner ℝ e y| * Real.sqrt (1 - t ^ 2) - ‖y - inner ℝ e y • e‖ * t)]
          rw [← hpyth y, hsqt] at hcs
          have h1 : (|inner ℝ e y| * t + ‖y - inner ℝ e y • e‖ * Real.sqrt (1 - t ^ 2)) ^ 2 ≤ 1 := by
            nlinarith [norm_nonneg y]
          nlinarith [mul_nonneg (abs_nonneg (inner ℝ e y)) ht0,
            mul_nonneg (norm_nonneg (y - inner ℝ e y • e)) (Real.sqrt_nonneg (1 - t ^ 2))]
        · intro t ht0 htR
          have h1 : inner ℝ e (R • e) = R := by
            rw [inner_smul_right, real_inner_self_eq_norm_sq, he]; ring
          rw [h1, sub_self, norm_zero, zero_mul, add_zero, abs_of_pos hR_pos]
          exact (le_div_iff₀' hR_pos).mp (by simpa [mul_comm] using htR)
        · intro t ht0 htR
          have h1 : inner ℝ e (-(R • e)) = -R := by
            rw [inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, he]; ring
          rw [h1, neg_smul, sub_neg_eq_add, neg_add_cancel, norm_zero, zero_mul, add_zero,
            abs_neg, abs_of_pos hR_pos]
          exact (le_div_iff₀' hR_pos).mp (by simpa [mul_comm] using htR)
      intro hz
      have hzC : z ∈ C := hsp_sub hz
      dsimp only [μ]
      split_ifs with hbranch
      · by_cases hz0 : z = 0
        · rw [hz0, norm_zero]; exact zero_le_one
        · have hzn_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
          let t : ℝ := |inner ℝ e z| / ‖z‖
          have ht0 : 0 ≤ t := div_nonneg (abs_nonneg _) hzn_pos.le
          have htR : t ≤ 1 / R := by
            rw [div_le_div_iff₀ hzn_pos hR_pos, one_mul]
            have hsq : (|inner ℝ e z| * R) ^ 2 ≤ ‖z‖ ^ 2 := by
              rw [hpyth z, mul_pow]
              have : (sR * |inner ℝ e z|) ^ 2 ≤ ‖z - inner ℝ e z • e‖ ^ 2 :=
                pow_le_pow_left₀ (mul_nonneg hsR_nonneg (abs_nonneg _)) hbranch 2
              rw [mul_pow, hsR_sq] at this
              linarith
            nlinarith [mul_nonneg (abs_nonneg (inner ℝ e z)) hR_pos.le, hzn_pos]
          have hCeval := hzC t ht0 htR
          have hsqrt_t : Real.sqrt (1 - t ^ 2) = ‖z - inner ℝ e z • e‖ / ‖z‖ := by
            have h1 : 1 - t ^ 2 = (‖z - inner ℝ e z • e‖ / ‖z‖) ^ 2 := by
              dsimp only [t]; rw [div_pow, div_pow]; field_simp [hzn_pos.ne']; linarith [hpyth z]
            rw [h1, Real.sqrt_sq (div_nonneg (norm_nonneg _) hzn_pos.le)]
          rw [hsqrt_t] at hCeval
          have hlhs : |inner ℝ e z| * t + ‖z - inner ℝ e z • e‖ * (‖z - inner ℝ e z • e‖ / ‖z‖) =
              ‖z‖ := by
            dsimp only [t]; field_simp [hzn_pos.ne']; linarith [hpyth z]
          linarith
      · have hCeval := hzC (1 / R) (div_nonneg zero_le_one hR_pos.le) (le_refl _)
        have hsqrtR : Real.sqrt (1 - (1 / R) ^ 2) = sR / R := by
          have h1 : 1 - (1 / R) ^ 2 = (sR / R) ^ 2 := by
            rw [div_pow, div_pow, hsR_sq]; field_simp [hR_pos.ne']
          rw [h1, Real.sqrt_sq (div_nonneg hsR_nonneg hR_pos.le)]
        rw [hsqrtR] at hCeval
        have heq : (|inner ℝ e z| + sR * ‖z - inner ℝ e z • e‖) / R =
            |inner ℝ e z| * (1 / R) + ‖z - inner ℝ e z • e‖ * (sR / R) := by ring
        linarith
    · -- `⊇`: if `μ z ≤ 1`, express `z` as a convex combination of `± R e` and a point in `closedBall 0 1`.
      intro hμle
      dsimp only [μ] at hμle
      split_ifs at hμle with hbranch
      · exact closedBall_subset_spindle R e (by rw [Metric.mem_closedBall, dist_zero_right]; exact hμle)
      · push Not at hbranch
        have hsR_pos : 0 < sR := by
          by_contra hle; push Not at hle
          have hsR0 : sR = 0 := le_antisymm hle hsR_nonneg
          rw [hsR0, zero_mul] at hbranch
          linarith [norm_nonneg (z - inner ℝ e z • e)]
        have hlin : |inner ℝ e z| + sR * ‖z - inner ℝ e z • e‖ ≤ R :=
          (div_le_one hR_pos).mp hμle
        let pole : Rn n := if 0 ≤ inner ℝ e z then R • e else -(R • e)
        have hpole_mem : pole ∈ spindle R e := by
          dsimp only [pole]; split_ifs
          · exact pos_pole_mem_spindle R e
          · exact neg_pole_mem_spindle R e
        have h1_pos : 0 < |inner ℝ e z| := by
          by_contra hle; push Not at hle
          have h0 : |inner ℝ e z| = 0 := le_antisymm hle (abs_nonneg _)
          rw [h0, mul_zero] at hbranch
          linarith [norm_nonneg (z - inner ℝ e z • e)]
        -- Set `θ := 1 - R * ‖z_⊥‖ / sR`? Wait: if `‖z‖ ≤ 1`, already in ball!
        by_cases hball : ‖z‖ ≤ 1
        · exact closedBall_subset_spindle R e (by rw [Metric.mem_closedBall, dist_zero_right]; exact hball)
        · push Not at hball
          let a : ℝ := (|inner ℝ e z| - ‖z - inner ℝ e z • e‖ / sR) / R
          have ha_pos : 0 < a := by
            dsimp only [a]
            apply div_pos _ hR_pos
            rw [sub_pos, div_lt_iff₀ hsR_pos]
            linarith
          have ha_le1 : a ≤ 1 := by
            dsimp only [a]; rw [div_le_one hR_pos]
            have hnn : 0 ≤ ‖z - inner ℝ e z • e‖ / sR := div_nonneg (norm_nonneg _) hsR_pos.le
            have hnn2 : 0 ≤ sR * ‖z - inner ℝ e z • e‖ := mul_nonneg hsR_pos.le (norm_nonneg _)
            linarith
          by_cases ha1 : a = 1
          · -- Pure polar segment point: `‖z_⊥‖ = 0` and `|⟨e, z⟩| ≤ R`.
            have hzp0 : ‖z - inner ℝ e z • e‖ = 0 := by
              have h1 : |inner ℝ e z| - ‖z - inner ℝ e z • e‖ / sR = R := by
                dsimp only [a] at ha1; exact (div_eq_one_iff_eq hR_pos.ne').mp ha1
              have h2 : sR * ‖z - inner ℝ e z • e‖ + ‖z - inner ℝ e z • e‖ / sR ≤ 0 := by linarith
              have h3 : (sR + 1 / sR) * ‖z - inner ℝ e z • e‖ ≤ 0 := by
                have heq : (sR + 1 / sR) * ‖z - inner ℝ e z • e‖ =
                    sR * ‖z - inner ℝ e z • e‖ + ‖z - inner ℝ e z • e‖ / sR := by ring
                linarith
              have hpos : 0 < sR + 1 / sR := by positivity
              nlinarith [norm_nonneg (z - inner ℝ e z • e)]
            have hz_eq : z = (|inner ℝ e z| / R) • pole := by
              have hz_sub : z = inner ℝ e z • e := sub_eq_zero.mp (norm_eq_zero.mp hzp0)
              dsimp only [pole]; split_ifs with h
              · rw [abs_of_nonneg h, smul_smul, div_mul_cancel₀ _ hR_pos.ne']; exact hz_sub
              · push Not at h
                rw [abs_of_neg h, smul_neg, smul_smul, neg_div, neg_mul,
                  div_mul_cancel₀ _ hR_pos.ne', neg_smul, neg_neg]; exact hz_sub
            have hlam0 : 0 ≤ |inner ℝ e z| / R := div_nonneg (abs_nonneg _) hR_pos.le
            have hlam1 : |inner ℝ e z| / R ≤ 1 := by
              rw [div_le_one hR_pos]; rw [hzp0, mul_zero, add_zero] at hlin; exact hlin
            have h0 : (0 : Rn n) ∈ spindle R e :=
              closedBall_subset_spindle R e (Metric.mem_closedBall_self zero_le_one)
            have hcomb := (convex_spindle R e) h0 hpole_mem (sub_nonneg.mpr hlam1) hlam0 (by ring)
            rw [smul_zero, zero_add] at hcomb
            rwa [hz_eq]
          · have ha_lt1 : a < 1 := lt_of_le_of_ne ha_le1 ha1
            have h1ma_pos : 0 < 1 - a := sub_pos.mpr ha_lt1
            let w : Rn n := (1 - a)⁻¹ • (z - a • pole)
            have hw_ball : w ∈ Metric.closedBall (0 : Rn n) 1 := by
              rw [Metric.mem_closedBall, dist_zero_right]
              have hnorm_le : ‖z - a • pole‖ ≤ 1 - a := by
                have hinner_pole : inner ℝ e (a • pole) = if 0 ≤ inner ℝ e z then a * R else -(a * R) := by
                  dsimp only [pole]; split_ifs
                  · rw [smul_smul, inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
                  · rw [smul_neg, inner_neg_right, smul_smul, inner_smul_right,
                      real_inner_self_eq_norm_sq, he, one_pow, mul_one]
                have hinner_diff : |inner ℝ e (z - a • pole)| = ‖z - inner ℝ e z • e‖ / sR := by
                  rw [inner_sub_right, hinner_pole]
                  have haR : a * R = |inner ℝ e z| - ‖z - inner ℝ e z • e‖ / sR := by
                    dsimp only [a]; exact div_mul_cancel₀ _ hR_pos.ne'
                  split_ifs with h
                  · rw [haR, abs_of_nonneg h]
                    have heq : inner ℝ e z - (inner ℝ e z - ‖z - inner ℝ e z • e‖ / sR) =
                        ‖z - inner ℝ e z • e‖ / sR := by ring
                    rw [heq, abs_of_nonneg (div_nonneg (norm_nonneg _) hsR_pos.le)]
                  · push Not at h
                    rw [haR, abs_of_neg h]
                    have heq : inner ℝ e z - -(-inner ℝ e z - ‖z - inner ℝ e z • e‖ / sR) =
                        -(‖z - inner ℝ e z • e‖ / sR) := by ring
                    rw [heq, abs_neg, abs_of_nonneg (div_nonneg (norm_nonneg _) hsR_pos.le)]
                have hperp_diff : z - a • pole - inner ℝ e (z - a • pole) • e =
                    z - inner ℝ e z • e := by
                  rw [inner_sub_right, hinner_pole]
                  dsimp only [pole]; split_ifs
                  · rw [smul_smul, sub_smul]; abel
                  · rw [smul_neg, smul_smul, sub_smul, neg_smul]; abel
                have hsq_diff : ‖z - a • pole‖ ^ 2 = (R * ‖z - inner ℝ e z • e‖ / sR) ^ 2 := by
                  rw [hpyth (z - a • pole), hinner_diff, hperp_diff]
                  have hR2 : R ^ 2 = sR ^ 2 + 1 := by linarith [hsR_sq]
                  field_simp [hsR_pos.ne']
                  rw [hR2]; ring
                have hle_1ma : R * ‖z - inner ℝ e z • e‖ / sR ≤ 1 - a := by
                  have h1ma_eq : 1 - a = (R - |inner ℝ e z| + ‖z - inner ℝ e z • e‖ / sR) / R := by
                    dsimp only [a]; field_simp [hR_pos.ne']; ring
                  rw [h1ma_eq, div_le_div_iff₀ hsR_pos hR_pos]
                  have hR2 : R ^ 2 = sR ^ 2 + 1 := by linarith [hsR_sq]
                  have hident : R * ‖z - inner ℝ e z • e‖ * R -
                      (R - |inner ℝ e z| + ‖z - inner ℝ e z • e‖ / sR) * sR =
                      sR * (|inner ℝ e z| + sR * ‖z - inner ℝ e z • e‖ - R) := by
                    field_simp [hsR_pos.ne']; rw [hR2]; ring
                  have hnonpos : sR * (|inner ℝ e z| + sR * ‖z - inner ℝ e z • e‖ - R) ≤ 0 :=
                    mul_nonpos_of_nonneg_of_nonpos hsR_pos.le (by linarith)
                  linarith
                have hsq_le : ‖z - a • pole‖ ^ 2 ≤ (1 - a) ^ 2 := by
                  rw [hsq_diff]
                  exact pow_le_pow_left₀ (by positivity) hle_1ma 2
                nlinarith [norm_nonneg (z - a • pole), h1ma_pos]
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h1ma_pos)]
              rw [inv_mul_le_iff₀ h1ma_pos, mul_one]; exact hnorm_le
            have hz_comb : a • pole + (1 - a) • w = z := by
              dsimp only [w]
              rw [smul_smul, mul_inv_cancel₀ h1ma_pos.ne', one_smul, add_sub_cancel]
            rw [← hz_comb]
            exact (convex_spindle R e) hpole_mem (closedBall_subset_spindle R e hw_ball)
              ha_pos.le h1ma_pos.le (by ring)
  -- Deduce `gauge (spindle R e) p = μ p` from `z ∈ spindle R e ↔ μ z ≤ 1` and homogeneity.
  change gauge (spindle R e) p = μ p
  have hS_eq : {r : ℝ | 0 < r ∧ p ∈ r • spindle R e} = {r : ℝ | 0 < r ∧ μ p ≤ r} := by
    ext r
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hr, hmem⟩
      rw [mem_smul_set_iff_inv_smul_mem₀ hr.ne', hmem_iff,
        hμ_hom r⁻¹ (inv_nonneg.mpr hr.le), inv_mul_le_iff₀ hr, mul_one] at hmem
      exact ⟨hr, hmem⟩
    · rintro ⟨hr, hle⟩
      refine ⟨hr, ?_⟩
      rw [mem_smul_set_iff_inv_smul_mem₀ hr.ne', hmem_iff,
        hμ_hom r⁻¹ (inv_nonneg.mpr hr.le), inv_mul_le_iff₀ hr, mul_one]
      exact hle
  rw [gauge, hS_eq]
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hmem : μ p + ε ∈ {r : ℝ | 0 < r ∧ μ p ≤ r} :=
      ⟨by linarith [hμ_nonneg p], by linarith⟩
    exact csInf_le ⟨0, fun r hr ↦ hr.1.le⟩ hmem
  · refine le_csInf ⟨μ p + 1, by linarith [hμ_nonneg p], by linarith⟩ ?_
    intro r hr; exact hr.2

end

end Spindle
end Hadwiger4D
