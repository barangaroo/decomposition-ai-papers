import Mathlib
import Solution.Interfaces
import Solution.Spherical.Applications
import Solution.JohnMeanWidth
import Solution.John.Parallelepiped
import SharpNearCube3D

open Set Metric Finset MeasureTheory
open scoped Topology BigOperators Classical

namespace Hadwiger3D
namespace SharpNearCube

noncomputable section

/-!
# Theorem 3: Sharp 3D High Mean-Width John Rigidity (`I_S > 3/2 - 3/(2·10⁸)`, widening `3/2 - 10⁻¹²`)

Using:
1. Axis reflection `R_{u₀} ∈ O(3)` + convexity of `F` + sublinearity of `h_S`, halving the
   effective cone slope to `L_eff = 1733 / 1000` (vs `5` previously).
2. Two disjoint antipodal `N = 100`-tier nested spherical caps evaluated solely via `σSphere_cap_eq`.
3. Two-threshold John contact clustering (`γ₀ = 1/2` to pick `t1, t2, t3` with tight inner products
   `≤ (11/10) M` and `≤ (17/4) M`, then Pythagorean `(4, 3, 5)` clustering `γ = 4/5` for `F(u)`),
   yielding `(9/10) • Q₃ ⊆ A(S') ⊆ Q₃` whenever `M = 1/150` (`I_S > 3/2 - 3/(2·10⁸)`).
-/

/-- Reflection across the axis `e₂`: `(x 0, x 1, x 2) ↦ (-x 0, -x 1, x 2)` as a linear isometry. -/
private def reflAxisE2 : R3 ≃ₗᵢ[ℝ] R3 :=
  let e : R3 ≃ₗ[ℝ] R3 :=
    { toFun := fun x => mk3 (-x 0) (-x 1) (x 2)
      invFun := fun x => mk3 (-x 0) (-x 1) (x 2)
      left_inv := fun x => by ext i; fin_cases i <;> simp [mk3]
      right_inv := fun x => by ext i; fin_cases i <;> simp [mk3]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [mk3] <;> ring
      map_smul' := fun r x => by ext i; fin_cases i <;> simp [mk3] }
  { e with
    norm_map' := fun x => by
      have hsq : ‖e x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_eq_sum3, inner_eq_sum3]
        simp only [e, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, mk3_0, mk3_1, mk3_2]
        ring
      nlinarith [norm_nonneg (e x), norm_nonneg x] }

/-- Construct an orthogonal reflection `R : R3 ≃ₗᵢ[ℝ] R3` across any unit axis `u₀ : S2`,
satisfying `u + R u = (2 * ⟨u₀, u⟩) • u₀`. -/
private lemma exists_axis_reflection (u₀ : S2) :
    ∃ R : R3 ≃ₗᵢ[ℝ] R3, ∀ u : R3, u + R u = (2 * inner ℝ u₀.1 u) • u₀.1 := by
  have hu₀ : ‖u₀.1‖ = 1 := mem_sphere_zero_iff_norm.mp u₀.2
  obtain ⟨Q, hQ⟩ := exists_linearIsometryEquiv_e2 hu₀
  let R : R3 ≃ₗᵢ[ℝ] R3 := Q.symm.trans (reflAxisE2.trans Q)
  refine ⟨R, fun u => ?_⟩
  let v : R3 := Q.symm u
  have hv2 : v 2 = inner ℝ u₀.1 u := by
    calc v 2 = inner ℝ (stdBasisVec 2) v := (inner_stdBasisVec 2 v).symm
      _ = inner ℝ (Q (stdBasisVec 2)) (Q v) := (Q.inner_map_map _ _).symm
      _ = inner ℝ u₀.1 u := by rw [hQ, Q.apply_symm_apply]
  have hsum_v : v + reflAxisE2 v = (2 * v 2) • stdBasisVec 2 := by
    ext i; fin_cases i
    · simp [reflAxisE2, mk3, stdBasisVec]
    · simp [reflAxisE2, mk3, stdBasisVec]
    · simp [reflAxisE2, mk3, stdBasisVec]; ring
  calc u + R u = Q v + Q (reflAxisE2 v) := by simp [R, v]
    _ = Q (v + reflAxisE2 v) := (map_add Q _ _).symm
    _ = Q ((2 * v 2) • stdBasisVec 2) := by rw [hsum_v]
    _ = (2 * v 2) • Q (stdBasisVec 2) := map_smul Q _ _
    _ = (2 * inner ℝ u₀.1 u) • u₀.1 := by rw [hv2, hQ]

/-- Sum of squares `∑ k ∈ Finset.Ico (1 : ℕ) 100, (k : ℝ)^2 = 328350`. -/
private lemma sum_sq_Ico_1_100 :
    ∑ k ∈ Finset.Ico (1 : ℕ) 100, ((k : ℝ) ^ 2) = 328350 := by
  have hgen : ∀ n : ℕ, 6 * (∑ k ∈ Finset.range n, (k : ℝ) ^ 2) =
      ((n : ℝ) - 1) * (n : ℝ) * (2 * (n : ℝ) - 1) := by
    intro n; induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast; ring
  have h100 := hgen 100
  have hsplit : ∑ k ∈ Finset.range 100, (k : ℝ) ^ 2 = ∑ k ∈ Finset.Ico (1 : ℕ) 100, (k : ℝ) ^ 2 := by
    have h1 : Finset.range 100 = insert 0 (Finset.Ico (1 : ℕ) 100) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [h1, Finset.sum_insert (by simp)]; simp
  rw [hsplit] at h100
  norm_num at h100
  linarith

/-- **Step 1 (Reflection-Convexity + Antipodal 100-Tier Nested-Cap `L∞`-from-`L¹` Bound on `S²`)**:
For a symmetric convex body `S'` with `‖x‖ ≤ 17321/10000` on `S'` and `F u = ∑ c_s |⟨v_s, u⟩|`,
if `g u = F u - h_{S'}(u) ≥ 0` satisfies `∫_{S²} g dσ̃ < 3 / (2 · 10⁸)`, then `g u < 1/150`
for EVERY `u : S2`. -/
lemma sphere_sup_lt_1_150 {S' : Set R3} (hS' : IsConvexBody S')
    (hS'_ne : S'.Nonempty) (hS'_sym : ∀ x ∈ S', -x ∈ S')
    (hS'_rad : ∀ x ∈ S', ‖x‖ ≤ (17321 : ℝ) / 10000)
    {r : ℕ} {v : Fin r → R3} {c : Fin r → ℝ}
    (hc_pos : ∀ s : Fin r, 0 < c s)
    (hpt : ∀ u : R3, supportFn S' u ≤ ∑ s : Fin r, c s * |inner ℝ (v s) u|)
    (hg_int : ∫ u : S2, ((∑ s : Fin r, c s * |inner ℝ (v s) u.1|) - supportFn S' u.1) ∂σSphere <
      (3 : ℝ) / (2 * (10 : ℝ) ^ 8)) :
    ∀ u : S2, (∑ s : Fin r, c s * |inner ℝ (v s) u.1|) - supportFn S' u.1 < (1 : ℝ) / 150 := by
  have : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : R3) 1)
  let F : R3 → ℝ := fun u => ∑ s : Fin r, c s * |inner ℝ (v s) u|
  let g : S2 → ℝ := fun u => F u.1 - supportFn S' u.1
  have hg_cont : Continuous g := by
    have h1 : Continuous (fun u : S2 => F u.1) :=
      continuous_finsetSum _ fun s _ =>
        continuous_const.mul (continuous_abs.comp (continuous_const.inner (𝕜 := ℝ) continuous_subtype_val))
    have h2 : Continuous (fun u : S2 => supportFn S' u.1) :=
      (supportFn_continuous hS'.1 hS'_ne).comp continuous_subtype_val
    exact h1.sub h2
  have hg_int' : Integrable g σSphere :=
    hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg_nn : ∀ u : S2, 0 ≤ g u := fun u => sub_nonneg.mpr (hpt u.1)
  -- Evenness: `supportFn S' (-w) = supportFn S' w` and `F (-w) = F w`.
  have hh_even : ∀ w : R3, supportFn S' (-w) = supportFn S' w := fun w => by
    apply le_antisymm
    · rw [supportFn_le_iff hS'.1 hS'_ne]; intro x hx
      have hmx : -x ∈ S' := hS'_sym x hx
      calc inner ℝ x (-w) = inner ℝ (-x) w := by simp [inner_neg_left, inner_neg_right]
        _ ≤ supportFn S' w := inner_le_supportFn hS'.1 hmx w
    · rw [supportFn_le_iff hS'.1 hS'_ne]; intro x hx
      have hmx : -x ∈ S' := hS'_sym x hx
      calc inner ℝ x w = inner ℝ (-x) (-w) := by simp [inner_neg_left, inner_neg_right]
        _ ≤ supportFn S' (-w) := inner_le_supportFn hS'.1 hmx (-w)
  have hF_even : ∀ w : R3, F (-w) = F w := fun w => by
    dsimp only [F]; refine Finset.sum_congr rfl fun s _ => by rw [inner_neg_right, abs_neg]
  have hh_subadd : ∀ a b : R3, supportFn S' (a + b) ≤ supportFn S' a + supportFn S' b := fun a b => by
    rw [supportFn_le_iff hS'.1 hS'_ne]; intro x hx
    rw [inner_add_right]
    exact add_le_add (inner_le_supportFn hS'.1 hx a) (inner_le_supportFn hS'.1 hx b)
  have hh_rad_bd : ∀ w : R3, supportFn S' w ≤ (17321 : ℝ) / 10000 * ‖w‖ := fun w => by
    rw [supportFn_le_iff hS'.1 hS'_ne]; intro x hx
    calc inner ℝ x w ≤ ‖x‖ * ‖w‖ := real_inner_le_norm x w
      _ ≤ (17321 : ℝ) / 10000 * ‖w‖ := mul_le_mul_of_nonneg_right (hS'_rad x hx) (norm_nonneg w)
  have hF_tri : ∀ a b : R3, F (a + b) ≤ F a + F b := fun a b => by
    dsimp only [F]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [← mul_add, inner_add_right]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (hc_pos s).le
  intro u₀
  by_contra hge; push Not at hge
  obtain ⟨R, hR⟩ := exists_axis_reflection u₀
  let gt : S2 → ℝ := fun u => (g u + g (sphereMap R u)) / 2
  have hgR_int : Integrable (fun u => g (sphereMap R u)) σSphere :=
    (hg_cont.comp (Continuous.subtype_mk (R.continuous.comp continuous_subtype_val) _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hgt_int : Integrable gt σSphere := (hg_int'.add hgR_int).div_const 2
  have hgt_eq : ∫ u : S2, gt u ∂σSphere = ∫ u : S2, g u ∂σSphere := by
    dsimp only [gt]
    rw [integral_div, integral_add hg_int' hgR_int, integral_comp_sphereMap R g]
    ring
  have hgt_nn : ∀ u : S2, 0 ≤ gt u := fun u => by dsimp only [gt]; linarith [hg_nn u, hg_nn (sphereMap R u)]
  let negS2 : S2 → S2 := fun u => ⟨-u.1, by simp [mem_sphere_zero_iff_norm.mp u.2]⟩
  have hgt_even : ∀ u : S2, gt (negS2 u) = gt u := fun u => by
    dsimp only [gt, g, negS2, sphereMap]
    rw [map_neg, hF_even, hh_even, hF_even, hh_even]
  let M : ℝ := (1 : ℝ) / 150
  let L : ℝ := (1733 : ℝ) / 1000
  let rad : ℝ := M / L
  have hrad_pos : 0 < rad := by dsimp only [rad, M, L]; norm_num
  have hrad_lt1 : rad < 1 := by dsimp only [rad, M, L]; norm_num
  -- Cone lower bound on `C(u₀, rad)`: `gt u ≥ M - L * dist u.1 u₀.1`!
  have hcone_pos : ∀ u : S2, dist u.1 u₀.1 ≤ rad → M - L * dist u.1 u₀.1 ≤ gt u := by
    intro u hdist
    have hu_norm : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hu0_norm : ‖u₀.1‖ = 1 := mem_sphere_zero_iff_norm.mp u₀.2
    let d : ℝ := dist u.1 u₀.1
    have hd_nn : 0 ≤ d := dist_nonneg
    let c0 : ℝ := inner ℝ u₀.1 u.1
    have hc0_eq : c0 = 1 - d ^ 2 / 2 := by
      have hsq : d ^ 2 = 2 - 2 * c0 := by
        dsimp only [d, c0]; rw [dist_eq_norm, norm_sub_sq_real, hu_norm, hu0_norm, real_inner_comm]
        ring
      linarith
    have hc0_nn : 0 ≤ c0 := by rw [hc0_eq]; dsimp only [d] at *; nlinarith [hrad_lt1]
    let w : R3 := u.1 - c0 • u₀.1
    have hw_norm : ‖w‖ ≤ d := by
      have hsq : ‖w‖ ^ 2 = 1 - c0 ^ 2 := by
        dsimp only [w]
        rw [norm_sub_sq_real, hu_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0_nn,
          hu0_norm, mul_one, real_inner_smul_right, real_inner_comm u₀.1 u.1]
        dsimp only [c0]; ring
      have hle : 1 - c0 ^ 2 ≤ d ^ 2 := by rw [hc0_eq]; nlinarith [hrad_lt1]
      nlinarith [norm_nonneg w, hd_nn]
    have hRu_eq : R u.1 = c0 • u₀.1 - w := by
      have h1 := hR u.1; dsimp only [c0, w] at h1 ⊢
      rw [two_mul, add_smul] at h1
      have h2 : R u.1 = (inner ℝ u₀.1 u.1 • u₀.1 + inner ℝ u₀.1 u.1 • u₀.1) - u.1 := eq_sub_of_add_eq' h1
      rw [h2]; abel
    have hu_decomp : u.1 = c0 • u₀.1 + w := by dsimp only [w]; abel
    have hF_lb : 2 * c0 * F u₀.1 ≤ F u.1 + F (R u.1) := by
      have h1 := hF_tri u.1 (R u.1)
      rw [hR u.1] at h1
      have hhom : F ((2 * c0) • u₀.1) = (2 * c0) * F u₀.1 := by
        dsimp only [F]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => ?_
        rw [real_inner_smul_right, abs_mul, abs_of_nonneg (by linarith)]; ring
      linarith
    have hh_ub1 : supportFn S' u.1 ≤ c0 * supportFn S' u₀.1 + (17321 : ℝ) / 10000 * d := by
      rw [hu_decomp]
      calc supportFn S' (c0 • u₀.1 + w)
          ≤ supportFn S' (c0 • u₀.1) + supportFn S' w := hh_subadd _ _
        _ = c0 * supportFn S' u₀.1 + supportFn S' w := by rw [supportFn_smul_nonneg hS'.1 hS'_ne hc0_nn]
        _ ≤ c0 * supportFn S' u₀.1 + (17321 : ℝ) / 10000 * ‖w‖ := by linarith [hh_rad_bd w]
        _ ≤ c0 * supportFn S' u₀.1 + (17321 : ℝ) / 10000 * d := by nlinarith
    have hh_ub2 : supportFn S' (R u.1) ≤ c0 * supportFn S' u₀.1 + (17321 : ℝ) / 10000 * d := by
      rw [hRu_eq, sub_eq_add_neg]
      calc supportFn S' (c0 • u₀.1 + (-w))
          ≤ supportFn S' (c0 • u₀.1) + supportFn S' (-w) := hh_subadd _ _
        _ = c0 * supportFn S' u₀.1 + supportFn S' (-w) := by rw [supportFn_smul_nonneg hS'.1 hS'_ne hc0_nn]
        _ ≤ c0 * supportFn S' u₀.1 + (17321 : ℝ) / 10000 * ‖-w‖ := by linarith [hh_rad_bd (-w)]
        _ = c0 * supportFn S' u₀.1 + (17321 : ℝ) / 10000 * ‖w‖ := by rw [norm_neg]
        _ ≤ c0 * supportFn S' u₀.1 + (17321 : ℝ) / 10000 * d := by nlinarith
    have hgt_lb : c0 * M - (17321 : ℝ) / 10000 * d ≤ gt u := by
      have hgu0 : M ≤ g u₀ := hge
      dsimp only [gt, g, sphereMap] at hgu0 ⊢
      nlinarith
    -- Since `d ≤ rad = (1/150) / (1733/1000)`, `(d^2 / 2) * M ≤ (9/10000) * d`!
    have hquad : (d ^ 2 / 2) * M ≤ (9 : ℝ) / 10000 * d := by
      have hmr : (d / 2) * M ≤ (9 : ℝ) / 10000 := by
        dsimp only [d, M, rad, L] at hdist ⊢; linarith
      nlinarith
    rw [hc0_eq] at hgt_lb
    dsimp only [L, M, d] at hgt_lb hquad ⊢
    linarith
  let mu₀ : S2 := negS2 u₀
  have hcone_neg : ∀ u : S2, dist u.1 mu₀.1 ≤ rad → M - L * dist u.1 mu₀.1 ≤ gt u := fun u hd => by
    have hdeq : dist (negS2 u).1 u₀.1 = dist u.1 mu₀.1 := by
      dsimp only [negS2, mu₀]; rw [dist_eq_norm, dist_eq_norm]
      have : -u.1 - u₀.1 = -(u.1 - (-u₀.1)) := by abel
      rw [this, norm_neg]
    rw [← hgt_even u, ← hdeq]
    exact hcone_pos (negS2 u) (hdeq.symm ▸ hd)
  -- 100-tier nested antipodal caps:
  let Cp : ℕ → Set S2 := fun k => {u : S2 | dist u.1 u₀.1 ≤ ((k : ℝ) / 100) * rad}
  let Cm : ℕ → Set S2 := fun k => {u : S2 | dist u.1 mu₀.1 ≤ ((k : ℝ) / 100) * rad}
  have hCp_meas : ∀ k : ℕ, MeasurableSet (Cp k) := fun k =>
    (isClosed_le ((continuous_subtype_val).dist continuous_const) continuous_const).measurableSet
  have hCm_meas : ∀ k : ℕ, MeasurableSet (Cm k) := fun k =>
    (isClosed_le ((continuous_subtype_val).dist continuous_const) continuous_const).measurableSet
  have hdisj_pm : ∀ u : S2, ¬ (dist u.1 u₀.1 ≤ rad ∧ dist u.1 mu₀.1 ≤ rad) := by
    rintro u ⟨h1, h2⟩
    have htri : dist u₀.1 mu₀.1 ≤ dist u₀.1 u.1 + dist u.1 mu₀.1 := dist_triangle _ _ _
    have h2eq : dist u₀.1 mu₀.1 = 2 := by
      dsimp only [mu₀, negS2]; rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ u₀.1, norm_smul,
        Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2), mem_sphere_zero_iff_norm.mp u₀.2, mul_one]
    rw [dist_comm] at h1; linarith [hrad_lt1]
  -- Pointwise lower bound by the sum of `99 + 99` concentric cap indicators!
  let tier : ℕ → S2 → ℝ := fun k u =>
    (Cp k).indicator (fun _ => M / 100) u + (Cm k).indicator (fun _ => M / 100) u
  have htier_le : ∀ u : S2, ∑ k ∈ Finset.Ico (1 : ℕ) 100, tier k u ≤ gt u := by
    intro u
    have hsum_ind : ∀ (A : ℕ → Set S2) (center : S2),
        (∀ k, A k = {w : S2 | dist w.1 center.1 ≤ ((k : ℝ) / 100) * rad}) →
        (dist u.1 center.1 ≤ rad → M - L * dist u.1 center.1 ≤ gt u) →
        ∑ k ∈ Finset.Ico (1 : ℕ) 100, (A k).indicator (fun _ => M / 100) u ≤ gt u := by
      intro A center hA hcone
      let S_u := (Finset.Ico (1 : ℕ) 100).filter (fun k => u ∈ A k)
      have hsum_eq : ∑ k ∈ Finset.Ico (1 : ℕ) 100, (A k).indicator (fun _ => M / 100) u =
          (S_u.card : ℝ) * (M / 100) := by
        have h1 : ∑ k ∈ Finset.Ico (1 : ℕ) 100, (A k).indicator (fun _ => M / 100) u =
            ∑ k ∈ Finset.Ico (1 : ℕ) 100, if u ∈ A k then M / 100 else 0 :=
          Finset.sum_congr rfl fun k _ => Set.indicator_apply (A k) (fun _ => M / 100) u
        rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hsum_eq]
      by_cases hne : S_u.Nonempty
      · let k0 := S_u.min' hne
        have hk0_mem : k0 ∈ S_u := Finset.min'_mem S_u hne
        have hk0_Ico : k0 ∈ Finset.Ico (1 : ℕ) 100 := (Finset.mem_filter.mp hk0_mem).1
        have hk0_A : u ∈ A k0 := (Finset.mem_filter.mp hk0_mem).2
        have hk0_lt : k0 < 100 := (Finset.mem_Ico.mp hk0_Ico).2
        have hsub : S_u ⊆ Finset.Ico k0 100 := fun k hk =>
          Finset.mem_Ico.mpr ⟨Finset.min'_le S_u k hk, (Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1).2⟩
        have hcard : S_u.card ≤ 100 - k0 := by
          have := Finset.card_le_card hsub; simpa [Nat.card_Ico] using this
        have hcard_r : (S_u.card : ℝ) ≤ 100 - (k0 : ℝ) := by
          have h1 : (S_u.card : ℝ) ≤ ((100 - k0 : ℕ) : ℝ) := Nat.cast_le.mpr hcard
          rwa [Nat.cast_sub hk0_lt.le] at h1
        have hd_le : dist u.1 center.1 ≤ ((k0 : ℝ) / 100) * rad := by rw [hA] at hk0_A; exact hk0_A
        have hd_rad : dist u.1 center.1 ≤ rad := by
          have hk_le1 : (k0 : ℝ) / 100 ≤ 1 := by
            have h1 : (k0 : ℝ) ≤ 100 := Nat.cast_le.mpr hk0_lt.le
            linarith
          have hmul : ((k0 : ℝ) / 100) * rad ≤ rad := by nlinarith [hk_le1, hrad_pos]
          exact hd_le.trans hmul
        have hgt_ge := hcone hd_rad
        have hLr : L * rad = M := by dsimp only [rad, L, M]; norm_num
        have hM_nn : 0 ≤ M / 100 := by dsimp only [M]; norm_num
        calc (S_u.card : ℝ) * (M / 100) ≤ (100 - (k0 : ℝ)) * (M / 100) :=
              mul_le_mul_of_nonneg_right hcard_r hM_nn
          _ = M - L * (((k0 : ℝ) / 100) * rad) := by
              have : L * (((k0 : ℝ) / 100) * rad) = ((k0 : ℝ) / 100) * (L * rad) := by ring
              rw [this, hLr]; ring
          _ ≤ M - L * dist u.1 center.1 := by nlinarith [show (0 : ℝ) < L by dsimp only [L]; norm_num]
          _ ≤ gt u := hgt_ge
      · rw [Finset.not_nonempty_iff_eq_empty] at hne; rw [hne, Finset.card_empty, Nat.cast_zero, zero_mul]
        exact hgt_nn u
    dsimp only [tier]; rw [Finset.sum_add_distrib]
    by_cases hp : dist u.1 u₀.1 ≤ rad
    · have hm_not : ¬ dist u.1 mu₀.1 ≤ rad := fun hm => hdisj_pm u ⟨hp, hm⟩
      have hzero : ∑ k ∈ Finset.Ico (1 : ℕ) 100, (Cm k).indicator (fun _ => M / 100) u = 0 :=
        Finset.sum_eq_zero fun k hk => by
          apply Set.indicator_of_notMem; intro hmem; apply hm_not
          have hk_lt : k < 100 := (Finset.mem_Ico.mp hk).2
          have hk_le : (k : ℝ) / 100 ≤ 1 := by
            have h1 : (k : ℝ) ≤ 100 := Nat.cast_le.mpr hk_lt.le
            linarith
          have hm : dist u.1 mu₀.1 ≤ ((k : ℝ) / 100) * rad := hmem
          have hmul : ((k : ℝ) / 100) * rad ≤ rad := by nlinarith [hk_le, hrad_pos]
          exact hm.trans hmul
      rw [hzero, add_zero]
      exact hsum_ind Cp u₀ (fun _ => rfl) (hcone_pos u)
    · have hzero : ∑ k ∈ Finset.Ico (1 : ℕ) 100, (Cp k).indicator (fun _ => M / 100) u = 0 :=
        Finset.sum_eq_zero fun k hk => by
          apply Set.indicator_of_notMem; intro hmem; apply hp
          have hk_lt : k < 100 := (Finset.mem_Ico.mp hk).2
          have hk_le : (k : ℝ) / 100 ≤ 1 := by
            have h1 : (k : ℝ) ≤ 100 := Nat.cast_le.mpr hk_lt.le
            linarith
          have hm : dist u.1 u₀.1 ≤ ((k : ℝ) / 100) * rad := hmem
          have hmul : ((k : ℝ) / 100) * rad ≤ rad := by nlinarith [hk_le, hrad_pos]
          exact hm.trans hmul
      rw [hzero, zero_add]
      exact hsum_ind Cm mu₀ (fun _ => rfl) (hcone_neg u)
  -- Integrate term by term via `σSphere_cap_eq`!
  have htier_int : ∀ k ∈ Finset.Ico (1 : ℕ) 100, Integrable (tier k) σSphere := fun k _ =>
    ((integrable_const _).indicator (hCp_meas k)).add ((integrable_const _).indicator (hCm_meas k))
  have hlower : ∑ k ∈ Finset.Ico (1 : ℕ) 100, ∫ u : S2, tier k u ∂σSphere ≤ ∫ u : S2, gt u ∂σSphere := by
    rw [← integral_finsetSum _ htier_int]
    exact integral_mono (integrable_finsetSum _ htier_int) hgt_int htier_le
  have hterm_eq : ∀ k ∈ Finset.Ico (1 : ℕ) 100,
      ∫ u : S2, tier k u ∂σSphere = (M / 200) * (rad ^ 2 / 10000) * (k : ℝ) ^ 2 := fun k hk => by
    have hk_lt : k < 100 := (Finset.mem_Ico.mp hk).2
    have hδ0 : 0 ≤ ((k : ℝ) / 100) * rad := by positivity
    have hδ2 : ((k : ℝ) / 100) * rad ≤ 2 := by
      have : (k : ℝ) ≤ 100 := by exact_mod_cast hk_lt.le
      nlinarith [hrad_lt1]
    have hAp : σSphere.real (Cp k) = (((k : ℝ) / 100) * rad) ^ 2 / 4 := by
      rw [Measure.real, σSphere_cap_eq u₀ hδ0 hδ2, ENNReal.toReal_ofReal (by positivity)]
    have hAm : σSphere.real (Cm k) = (((k : ℝ) / 100) * rad) ^ 2 / 4 := by
      rw [Measure.real, σSphere_cap_eq mu₀ hδ0 hδ2, ENNReal.toReal_ofReal (by positivity)]
    dsimp only [tier]
    rw [integral_add ((integrable_const _).indicator (hCp_meas k)) ((integrable_const _).indicator (hCm_meas k)),
      integral_indicator_const _ (hCp_meas k), integral_indicator_const _ (hCm_meas k),
      smul_eq_mul, smul_eq_mul, hAp, hAm]
    ring
  rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum, sum_sq_Ico_1_100, hgt_eq] at hlower
  dsimp only [M, L, rad] at hlower
  norm_num at hlower hg_int
  linarith

/-- **Step 2a (Two-Threshold Pythagorean Contact Clustering from Uniform `1/150` Support-Gap)**:
Given a symmetric convex body `S'` in John's position with `F u - h_{S'}(u) < 1/150` on `S²`,
construct an invertible linear map `A` with `(9/10) • Q₃ ⊆ A '' S' ⊆ Q₃`. -/
private lemma john_near_cube_from_sup_gap {S' : Set R3}
    (hS' : IsConvexBody S')
    (hB : Metric.closedBall (0 : R3) 1 ⊆ S')
    {r : ℕ} {v : Fin r → R3} {c : Fin r → ℝ}
    (hr : 3 ≤ r)
    (hv_norm : ∀ s : Fin r, ‖v s‖ = 1)
    (hc_pos : ∀ s : Fin r, 0 < c s)
    (hc_sum : ∑ s : Fin r, c s = 3)
    (hdecomp : ∀ x y : R3, inner ℝ x y = ∑ s : Fin r, c s * inner ℝ (v s) x * inner ℝ (v s) y)
    (hsupport : ∀ s : Fin r, ∀ x ∈ S', |inner ℝ (v s) x| ≤ 1)
    (hg_lt : ∀ u : S2, (∑ s : Fin r, c s * |inner ℝ (v s) u.1|) - supportFn S' u.1 < (1 : ℝ) / 150) :
    ∃ A : R3 ≃L[ℝ] R3,
      (fun z : R3 => ((9 : ℝ) / 10) • z) '' unitCube ⊆ A '' S' ∧
      A '' S' ⊆ unitCube := by
  have hS'_ne : S'.Nonempty := ⟨0, hB (Metric.mem_closedBall_self zero_le_one)⟩
  let F : R3 → ℝ := fun u => ∑ s : Fin r, c s * |inner ℝ (v s) u|
  let M : ℝ := (1 : ℝ) / 150
  have hM_nn : 0 ≤ M := by dsimp only [M]; norm_num
  have hgap_R3 : ∀ u : R3, F u - supportFn S' u ≤ M * ‖u‖ := fun u => by
    by_cases hu : u = 0
    · subst hu
      have h0S : supportFn S' 0 = 0 := le_antisymm
        (by rw [supportFn_le_iff hS'.1 hS'_ne]; intro x _; simp)
        ((inner_le_supportFn hS'.1 (hB (Metric.mem_closedBall_self zero_le_one)) 0).trans_eq' (by simp))
      simp [F, h0S]
    · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      let u0 : S2 := ⟨‖u‖⁻¹ • u, by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']⟩
      have hu_eq : u = ‖u‖ • u0.1 := by simp [u0, smul_smul, mul_inv_cancel₀ hpos.ne']
      have hF_hom : F u = ‖u‖ * F u0.1 := by
        conv_lhs => rw [hu_eq]
        dsimp only [F]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by rw [real_inner_smul_right, abs_mul, abs_of_pos hpos]; ring
      have hh_hom : supportFn S' u = ‖u‖ * supportFn S' u0.1 := by
        conv_lhs => rw [hu_eq]
        exact supportFn_smul_nonneg hS'.1 hS'_ne hpos.le u0.1
      rw [hF_hom, hh_hom, ← mul_sub]
      have hgu : F u0.1 - supportFn S' u0.1 ≤ M := (hg_lt u0).le
      nlinarith only [hpos, hgu]
  -- Fundamental identity: `∑ c_i |⟨v_i, v_t⟩| (1 - |⟨v_i, v_t⟩|) ≤ M` for every `t : Fin r`!
  have hsq_t : ∀ t : Fin r, ∑ i : Fin r, c i * |inner ℝ (v i) (v t)| ^ 2 = 1 := fun t => by
    have h1 := hdecomp (v t) (v t); rw [real_inner_self_eq_norm_sq, hv_norm t, one_pow] at h1
    calc ∑ i : Fin r, c i * |inner ℝ (v i) (v t)| ^ 2
        = ∑ i : Fin r, c i * inner ℝ (v i) (v t) * inner ℝ (v i) (v t) := Finset.sum_congr rfl fun i _ => by rw [sq_abs]; ring
      _ = 1 := h1.symm
  have hkey_t : ∀ t : Fin r, ∑ i : Fin r, c i * |inner ℝ (v i) (v t)| * (1 - |inner ℝ (v i) (v t)|) ≤ M := fun t => by
    have hvt_supp : supportFn S' (v t) = 1 := le_antisymm
      (by rw [supportFn_le_iff hS'.1 hS'_ne]; intro x hx; rw [real_inner_comm]; exact (le_abs_self _).trans (hsupport t x hx))
      (by have hmem : v t ∈ S' := hB (by rw [Metric.mem_closedBall, dist_zero_right, hv_norm t])
          calc (1 : ℝ) = inner ℝ (v t) (v t) := by rw [real_inner_self_eq_norm_sq, hv_norm t, one_pow]
            _ ≤ supportFn S' (v t) := inner_le_supportFn hS'.1 hmem (v t))
    have hsub : ∑ i : Fin r, c i * |inner ℝ (v i) (v t)| * (1 - |inner ℝ (v i) (v t)|) = F (v t) - 1 := by
      conv_rhs => rw [← hsq_t t]
      dsimp only [F]; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hgap := hgap_R3 (v t); rw [hvt_supp, hv_norm t, mul_one] at hgap; linarith
  have hle1 : ∀ i t : Fin r, |inner ℝ (v i) (v t)| ≤ 1 := fun i t => by
    calc |inner ℝ (v i) (v t)| ≤ ‖v i‖ * ‖v t‖ := abs_real_inner_le_norm _ _
      _ = 1 := by rw [hv_norm i, hv_norm t, mul_one]
  have hterm_nn : ∀ t i : Fin r, 0 ≤ c i * |inner ℝ (v i) (v t)| * (1 - |inner ℝ (v i) (v t)|) := fun t i =>
    mul_nonneg (mul_nonneg (hc_pos i).le (abs_nonneg _)) (sub_nonneg.mpr (hle1 i t))
  -- Threshold 1 (`γ₀ = 1/2`): select `t1, t2, t3` with `|⟨v_t2, v_t1⟩| ≤ (11/10) M` and `|⟨v_t3, v_t1⟩| + |⟨v_t3, v_t2⟩| ≤ (17/4) M`!
  let A0 : Fin r → Finset (Fin r) := fun t => Finset.univ.filter (fun i => (1 : ℝ) / 2 ≤ |inner ℝ (v i) (v t)|)
  let B0 : Fin r → Finset (Fin r) := fun t => Finset.univ.filter (fun i => |inner ℝ (v i) (v t)| < (1 : ℝ) / 2)
  have hB0_abs : ∀ t : Fin r, ∑ i ∈ B0 t, c i * |inner ℝ (v i) (v t)| ≤ 2 * M := fun t => by
    have h1 : ∑ i ∈ B0 t, c i * |inner ℝ (v i) (v t)| ≤
        2 * ∑ i ∈ B0 t, c i * |inner ℝ (v i) (v t)| * (1 - |inner ℝ (v i) (v t)|) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi => ?_
      simp only [B0, Finset.mem_filter] at hi
      have hci : 0 ≤ c i * |inner ℝ (v i) (v t)| := mul_nonneg (hc_pos i).le (abs_nonneg _)
      nlinarith
    have h2 := Finset.sum_le_univ_sum_of_nonneg (hterm_nn t) (s := B0 t)
    linarith [hkey_t t]
  have hA0_sum : ∀ t : Fin r, ∑ i ∈ A0 t, c i ≤ 1 + 3 * M := fun t => by
    have hdiff : ∑ i ∈ A0 t, c i * (1 - |inner ℝ (v i) (v t)| ^ 2) ≤ 3 * M := by
      have h1 : ∑ i ∈ A0 t, c i * (1 - |inner ℝ (v i) (v t)| ^ 2) ≤
          3 * ∑ i ∈ A0 t, c i * |inner ℝ (v i) (v t)| * (1 - |inner ℝ (v i) (v t)|) := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi => ?_
        simp only [A0, Finset.mem_filter] at hi
        have hfac : 1 - |inner ℝ (v i) (v t)| ^ 2 = (1 + |inner ℝ (v i) (v t)|) * (1 - |inner ℝ (v i) (v t)|) := by ring
        rw [hfac]
        have hmul : 0 ≤ c i * (1 - |inner ℝ (v i) (v t)|) := mul_nonneg (hc_pos i).le (sub_nonneg.mpr (hle1 i t))
        nlinarith only [hi.2, hle1 i t, hmul]
      have h2 := Finset.sum_le_univ_sum_of_nonneg (hterm_nn t) (s := A0 t)
      linarith [hkey_t t]
    have hsq_le : ∑ i ∈ A0 t, c i * |inner ℝ (v i) (v t)| ^ 2 ≤ 1 :=
      (Finset.sum_le_univ_sum_of_nonneg fun i => mul_nonneg (hc_pos i).le (sq_nonneg _)).trans_eq (hsq_t t)
    have hid : ∑ i ∈ A0 t, c i =
        (∑ i ∈ A0 t, c i * |inner ℝ (v i) (v t)| ^ 2) + ∑ i ∈ A0 t, c i * (1 - |inner ℝ (v i) (v t)| ^ 2) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    linarith
  let t1 : Fin r := ⟨0, by omega⟩
  have hB01_wt : 2 - 3 * M ≤ ∑ i ∈ B0 t1, c i := by
    have hdisj : Disjoint (A0 t1) (B0 t1) := Finset.disjoint_filter.mpr fun i _ h1 h2 => not_lt.mpr h1 h2
    have hunion : A0 t1 ∪ B0 t1 = Finset.univ := by
      ext i; simp only [A0, B0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact le_or_gt _ _
    have hsplit : ∑ i : Fin r, c i = (∑ i ∈ A0 t1, c i) + ∑ i ∈ B0 t1, c i := by rw [← hunion, Finset.sum_union hdisj]
    linarith [hc_sum, hA0_sum t1]
  obtain ⟨t2, _, h12⟩ : ∃ t2 ∈ B0 t1, |inner ℝ (v t2) (v t1)| ≤ (11 : ℝ) / 10 * M := by
    by_contra hall; push Not at hall
    have hgt : (11 : ℝ) / 10 * M * ∑ i ∈ B0 t1, c i ≤ ∑ i ∈ B0 t1, c i * |inner ℝ (v i) (v t1)| := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i hi => by nlinarith [(hall i hi).le, hc_pos i]
    have := hB0_abs t1; dsimp only [M] at hB01_wt hgt this; linarith
  let B012 : Finset (Fin r) := B0 t1 ∩ B0 t2
  have hB012_wt : 1 - 6 * M ≤ ∑ i ∈ B012, c i := by
    have hsub : Finset.univ ⊆ A0 t1 ∪ A0 t2 ∪ B012 := fun i _ => by
      simp only [A0, B0, B012, Finset.mem_union, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases le_or_gt ((1 : ℝ) / 2) |inner ℝ (v i) (v t1)| with h1 | h1
      · left; left; exact h1
      · rcases le_or_gt ((1 : ℝ) / 2) |inner ℝ (v i) (v t2)| with h2 | h2
        · left; right; exact h2
        · right; exact ⟨h1, h2⟩
    have hle1' : (3 : ℝ) ≤ ∑ i ∈ A0 t1 ∪ A0 t2 ∪ B012, c i := by
      rw [← hc_sum]; exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => (hc_pos i).le
    have hu_le : ∀ s1 s2 : Finset (Fin r), ∑ i ∈ s1 ∪ s2, c i ≤ (∑ i ∈ s1, c i) + ∑ i ∈ s2, c i := fun s1 s2 => by
      have := Finset.sum_union_inter (s₁ := s1) (s₂ := s2) (f := c)
      have hnn : 0 ≤ ∑ i ∈ s1 ∩ s2, c i := Finset.sum_nonneg fun i _ => (hc_pos i).le
      linarith
    linarith [hu_le (A0 t1 ∪ A0 t2) B012, hu_le (A0 t1) (A0 t2), hA0_sum t1, hA0_sum t2]
  obtain ⟨t3, _, h312⟩ : ∃ t3 ∈ B012, |inner ℝ (v t3) (v t1)| + |inner ℝ (v t3) (v t2)| ≤ (17 : ℝ) / 4 * M := by
    by_contra hall; push Not at hall
    have hgt : (17 : ℝ) / 4 * M * ∑ i ∈ B012, c i ≤
        ∑ i ∈ B012, c i * (|inner ℝ (v i) (v t1)| + |inner ℝ (v i) (v t2)|) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i hi => by nlinarith [(hall i hi).le, hc_pos i]
    have hsum_ub : ∑ i ∈ B012, c i * (|inner ℝ (v i) (v t1)| + |inner ℝ (v i) (v t2)|) ≤ 4 * M := by
      have hsp : ∑ i ∈ B012, c i * (|inner ℝ (v i) (v t1)| + |inner ℝ (v i) (v t2)|) =
          (∑ i ∈ B012, c i * |inner ℝ (v i) (v t1)|) + ∑ i ∈ B012, c i * |inner ℝ (v i) (v t2)| := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsp]
      have s1 := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.inter_subset_left (s₁ := B0 t1) (s₂ := B0 t2))
        fun i _ _ => mul_nonneg (hc_pos i).le (abs_nonneg _)).trans (hB0_abs t1)
      have s2 := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.inter_subset_right (s₁ := B0 t1) (s₂ := B0 t2))
        fun i _ _ => mul_nonneg (hc_pos i).le (abs_nonneg _)).trans (hB0_abs t2)
      linarith
    dsimp only [M] at hB012_wt hgt hsum_ub; linarith
  have h13 : |inner ℝ (v t3) (v t1)| ≤ (17 : ℝ) / 4 * M := by linarith [abs_nonneg (inner ℝ (v t3) (v t2))]
  have h23 : |inner ℝ (v t3) (v t2)| ≤ (17 : ℝ) / 4 * M := by linarith [abs_nonneg (inner ℝ (v t3) (v t1))]
  -- Threshold 2: Pythagorean `(4, 3, 5)` clusters `A t = {i | 4/5 ≤ |⟨v_i, v_t⟩|}`, `B t = {i | < 4/5}`!
  let A : Fin r → Finset (Fin r) := fun t => Finset.univ.filter (fun i => (4 : ℝ) / 5 ≤ |inner ℝ (v i) (v t)|)
  let B : Fin r → Finset (Fin r) := fun t => Finset.univ.filter (fun i => |inner ℝ (v i) (v t)| < (4 : ℝ) / 5)
  -- Pythagorean cross-angle bound: `i ∈ A a` and `|⟨v a, v b⟩| ≤ (17/4) M` ⟹ `|⟨v i, v b⟩| ≤ 377/600`!
  have hpyth_cross : ∀ (a b i : Fin r), |inner ℝ (v a) (v b)| ≤ (17 : ℝ) / 4 * M →
      i ∈ A a → |inner ℝ (v i) (v b)| ≤ (377 : ℝ) / 600 := fun a b i hab hi => by
    simp only [A, Finset.mem_filter] at hi
    let α := inner ℝ (v i) (v a)
    let w := v i - α • v a
    have hw_sq : ‖w‖ ^ 2 ≤ ((3 : ℝ) / 5) ^ 2 := by
      have hid : ‖w‖ ^ 2 = 1 - α ^ 2 := by
        dsimp only [w]
        rw [norm_sub_sq_real, hv_norm i, norm_smul, Real.norm_eq_abs, hv_norm a, mul_one,
          real_inner_smul_right, sq_abs]
        dsimp only [α]; ring
      have hα2 : ((4 : ℝ) / 5) ^ 2 ≤ α ^ 2 := by
        have h45 : (4 : ℝ) / 5 ≤ |α| := hi.2
        rw [← sq_abs α]; nlinarith only [h45]
      linarith
    have hw_le : ‖w‖ ≤ 3 / 5 := by nlinarith [norm_nonneg w]
    have hsplit : inner ℝ (v i) (v b) = α * inner ℝ (v a) (v b) + inner ℝ w (v b) := by
      have : v i = α • v a + w := by dsimp only [w]; abel
      conv_lhs => rw [this]
      rw [inner_add_left, real_inner_smul_left]
    have hcs1 : |α * inner ℝ (v a) (v b)| ≤ (17 : ℝ) / 4 * M := by
      rw [abs_mul]
      calc |α| * |inner ℝ (v a) (v b)| ≤ 1 * ((17 : ℝ) / 4 * M) :=
            mul_le_mul (hle1 i a) hab (abs_nonneg _) zero_le_one
        _ = (17 : ℝ) / 4 * M := one_mul _
    have hcs2 : |inner ℝ w (v b)| ≤ 3 / 5 := by
      calc |inner ℝ w (v b)| ≤ ‖w‖ * ‖v b‖ := abs_real_inner_le_norm _ _
        _ = ‖w‖ := by rw [hv_norm b, mul_one]
        _ ≤ 3 / 5 := hw_le
    rw [hsplit]
    have htri := abs_add_le (α * inner ℝ (v a) (v b)) (inner ℝ w (v b))
    dsimp only [M] at hcs1; linarith
  have hdisj_pair : ∀ (a b : Fin r), |inner ℝ (v a) (v b)| ≤ (17 : ℝ) / 4 * M → Disjoint (A a) (A b) := by
    intro a b hab
    dsimp only [A]
    refine Finset.disjoint_filter.mpr fun i _ ha hb => ?_
    have := hpyth_cross a b i hab (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ha⟩)
    linarith
  have hdisj12 : Disjoint (A t1) (A t2) := hdisj_pair t1 t2 (by rw [real_inner_comm]; linarith [h12, hM_nn])
  have hdisj13 : Disjoint (A t1) (A t3) := hdisj_pair t1 t3 (by rw [real_inner_comm]; exact h13)
  have hdisj23 : Disjoint (A t2) (A t3) := hdisj_pair t2 t3 (by rw [real_inner_comm]; exact h23)
  -- Sharp single-axis cluster margin: `∑_{A a} c_i |⟨v_i, v_a⟩| - ∑_{A b ∪ A d} c_i |⟨v_i, v_a⟩| ≥ 1 - (22/5) M`!
  have hcluster_lb : ∀ (a b d : Fin r),
      |inner ℝ (v b) (v a)| ≤ (17 : ℝ) / 4 * M →
      |inner ℝ (v d) (v a)| ≤ (17 : ℝ) / 4 * M →
      Disjoint (A b) (A d) →
      1 - (22 : ℝ) / 5 * M ≤
        (∑ i ∈ A a, c i * |inner ℝ (v i) (v a)|) -
        (∑ i ∈ A b, c i * |inner ℝ (v i) (v a)|) -
        (∑ i ∈ A d, c i * |inner ℝ (v i) (v a)|) := by
    intro a b d hba hda hbd
    let U := A b ∪ A d
    have hU_cross : ∀ i ∈ U, |inner ℝ (v i) (v a)| ≤ (377 : ℝ) / 600 := fun i hi => by
      rcases Finset.mem_union.mp hi with hb | hd
      · exact hpyth_cross b a i hba hb
      · exact hpyth_cross d a i hda hd
    have hU_sub : U ⊆ B a := fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, by linarith [hU_cross i hi]⟩
    let C := B a \ U
    have hUC_disj : Disjoint U C := Finset.disjoint_sdiff
    have hUC_eq : U ∪ C = B a := Finset.union_sdiff_of_subset hU_sub
    have hAB_disj : Disjoint (A a) (B a) := Finset.disjoint_filter.mpr fun i _ h1 h2 => not_lt.mpr h1 h2
    have hAB_eq : A a ∪ B a = Finset.univ := by
      ext i; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact le_or_gt _ _
    have hsq_split : (1 : ℝ) = (∑ i ∈ A a, c i * |inner ℝ (v i) (v a)| ^ 2) +
        (∑ i ∈ U, c i * |inner ℝ (v i) (v a)| ^ 2) + ∑ i ∈ C, c i * |inner ℝ (v i) (v a)| ^ 2 := by
      rw [← hsq_t a, ← hAB_eq, Finset.sum_union hAB_disj, ← hUC_eq, Finset.sum_union hUC_disj]; ring
    have hA_ge : ∑ i ∈ A a, c i * |inner ℝ (v i) (v a)| ^ 2 ≤ ∑ i ∈ A a, c i * |inner ℝ (v i) (v a)| :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (by nlinarith [hle1 i a, abs_nonneg (inner ℝ (v i) (v a))]) (hc_pos i).le
    have hU_bd : ∑ i ∈ U, c i * (|inner ℝ (v i) (v a)| + |inner ℝ (v i) (v a)| ^ 2) ≤
        (22 : ℝ) / 5 * ∑ i ∈ U, c i * |inner ℝ (v i) (v a)| * (1 - |inner ℝ (v i) (v a)|) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi => ?_
      have hx := hU_cross i hi; have hci := (hc_pos i).le; have hxa := abs_nonneg (inner ℝ (v i) (v a))
      have hfac : |inner ℝ (v i) (v a)| + |inner ℝ (v i) (v a)| ^ 2 ≤
          (22 : ℝ) / 5 * (|inner ℝ (v i) (v a)| * (1 - |inner ℝ (v i) (v a)|)) := by nlinarith
      nlinarith
    have hC_bd : ∑ i ∈ C, c i * |inner ℝ (v i) (v a)| ^ 2 ≤
        (22 : ℝ) / 5 * ∑ i ∈ C, c i * |inner ℝ (v i) (v a)| * (1 - |inner ℝ (v i) (v a)|) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi => ?_
      have hB : i ∈ B a := Finset.sdiff_subset hi
      have hx : |inner ℝ (v i) (v a)| < 4 / 5 := (Finset.mem_filter.mp hB).2
      have hci := (hc_pos i).le; have hxa := abs_nonneg (inner ℝ (v i) (v a))
      have hfac : |inner ℝ (v i) (v a)| ^ 2 ≤
          (22 : ℝ) / 5 * (|inner ℝ (v i) (v a)| * (1 - |inner ℝ (v i) (v a)|)) := by nlinarith
      nlinarith
    have hUC_sum : (∑ i ∈ U, c i * |inner ℝ (v i) (v a)| * (1 - |inner ℝ (v i) (v a)|)) +
        (∑ i ∈ C, c i * |inner ℝ (v i) (v a)| * (1 - |inner ℝ (v i) (v a)|)) ≤ M := by
      rw [← Finset.sum_union hUC_disj, hUC_eq]
      exact (Finset.sum_le_univ_sum_of_nonneg (hterm_nn a)).trans (hkey_t a)
    have hU_split : ∑ i ∈ U, c i * (|inner ℝ (v i) (v a)| + |inner ℝ (v i) (v a)| ^ 2) =
        (∑ i ∈ U, c i * |inner ℝ (v i) (v a)|) + ∑ i ∈ U, c i * |inner ℝ (v i) (v a)| ^ 2 := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    have hU_ab : ∑ i ∈ U, c i * |inner ℝ (v i) (v a)| =
        (∑ i ∈ A b, c i * |inner ℝ (v i) (v a)|) + ∑ i ∈ A d, c i * |inner ℝ (v i) (v a)| :=
      Finset.sum_union hbd
    rw [hU_split, hU_ab] at hU_bd
    have hUC_mul : (22 : ℝ) / 5 * (∑ i ∈ U, c i * |inner ℝ (v i) (v a)| * (1 - |inner ℝ (v i) (v a)|)) +
        (22 : ℝ) / 5 * (∑ i ∈ C, c i * |inner ℝ (v i) (v a)| * (1 - |inner ℝ (v i) (v a)|)) ≤
        (22 : ℝ) / 5 * M := by
      have h1 := mul_le_mul_of_nonneg_left hUC_sum (by norm_num : (0 : ℝ) ≤ 22 / 5)
      linarith only [h1]
    linarith only [hsq_split, hA_ge, hU_bd, hC_bd, hUC_mul]
  -- Build invertible continuous linear map `Llin x = mk3 ⟨v t1, x⟩ ⟨v t2, x⟩ ⟨v t3, x⟩`!
  let Llin : R3 →ₗ[ℝ] R3 :=
    { toFun := fun x => mk3 (inner ℝ (v t1) x) (inner ℝ (v t2) x) (inner ℝ (v t3) x)
      map_add' := fun x y => by ext i; fin_cases i <;> simp [mk3, inner_add_right]
      map_smul' := fun r x => by ext i; fin_cases i <;> simp [mk3, real_inner_smul_right] }
  have hL_inj : Function.Injective Llin := by
    rw [injective_iff_map_eq_zero]
    let G : R3 →ₗ[ℝ] R3 :=
      { toFun := fun y => y 0 • v t1 + y 1 • v t2 + y 2 • v t3
        map_add' := fun a b => by simp only [PiLp.add_apply, add_smul]; abel
        map_smul' := fun r a => by simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul, smul_add, smul_smul] }
    have hG_apply : ∀ y : R3, G y = y 0 • v t1 + y 1 • v t2 + y 2 • v t3 := fun _ => rfl
    have hG_inj : Function.Injective G := by
      rw [injective_iff_map_eq_zero]; intro y hy
      have hsq : ‖G y‖ ^ 2 = 0 := by rw [hy, norm_zero, sq, mul_zero]
      rw [← real_inner_self_eq_norm_sq] at hsq
      have hexp : inner ℝ (G y) (G y) =
          (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2 +
          2 * (y 0 * y 1 * inner ℝ (v t1) (v t2) +
               y 0 * y 2 * inner ℝ (v t1) (v t3) +
               y 1 * y 2 * inner ℝ (v t2) (v t3)) := by
        rw [hG_apply y]
        rw [inner_add_left, inner_add_left, inner_add_right, inner_add_right,
          inner_add_right, inner_add_right, inner_add_right, inner_add_right]
        simp only [real_inner_smul_left, real_inner_smul_right]
        simp only [real_inner_self_eq_norm_sq, hv_norm t1, hv_norm t2, hv_norm t3, one_pow]
        rw [real_inner_comm (v t1) (v t2), real_inner_comm (v t1) (v t3), real_inner_comm (v t2) (v t3)]; ring
      have hpair : ∀ (a b : ℝ) (t u : Fin r), |inner ℝ (v t) (v u)| ≤ (17 : ℝ) / 4 * M →
          |a * b * inner ℝ (v t) (v u)| ≤ (17 : ℝ) / 4 * M * (a ^ 2 + b ^ 2) / 2 := fun a b t u htu => by
        rw [abs_mul, abs_mul]
        have h1 : |a| * |b| ≤ (a ^ 2 + b ^ 2) / 2 := by have := sq_nonneg (|a| - |b|); rw [sub_sq, sq_abs, sq_abs] at this; linarith
        calc |a| * |b| * |inner ℝ (v t) (v u)| ≤ (a ^ 2 + b ^ 2) / 2 * ((17 : ℝ) / 4 * M) :=
              mul_le_mul h1 htu (abs_nonneg _) (by positivity)
          _ = (17 : ℝ) / 4 * M * (a ^ 2 + b ^ 2) / 2 := by ring
      have hb12 := hpair (y 0) (y 1) t1 t2 (by rw [real_inner_comm]; linarith [h12, hM_nn])
      have hb13 := hpair (y 0) (y 2) t1 t3 (by rw [real_inner_comm]; exact h13)
      have hb23 := hpair (y 1) (y 2) t2 t3 (by rw [real_inner_comm]; exact h23)
      have hlb : (1 - (17 : ℝ) / 2 * M) * ((y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2) ≤ 0 := by
        have l1 := (abs_le.mp hb12).1; have l2 := (abs_le.mp hb13).1; have l3 := (abs_le.mp hb23).1
        dsimp only [M] at l1 l2 l3 ⊢; linarith only [hsq, hexp, l1, l2, l3]
      have hsum0 : (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2 = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_right hlb (by dsimp only [M]; norm_num)) (by positivity)
      ext i; fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, PiLp.zero_apply] <;>
        nlinarith only [hsum0, sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2)]
    intro x hx
    obtain ⟨y, hy⟩ := LinearMap.surjective_of_injective hG_inj x
    have h0' : inner ℝ (v t1) x = 0 := by have := congrArg (fun z : R3 => z 0) hx; simpa [Llin, mk3] using this
    have h1' : inner ℝ (v t2) x = 0 := by have := congrArg (fun z : R3 => z 1) hx; simpa [Llin, mk3] using this
    have h2' : inner ℝ (v t3) x = 0 := by have := congrArg (fun z : R3 => z 2) hx; simpa [Llin, mk3] using this
    have hxx : inner ℝ x x = 0 := by
      calc inner ℝ x x = inner ℝ (G y) x := by rw [hy]
        _ = 0 := by rw [hG_apply y, inner_add_left, inner_add_left,
            real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, h0', h1', h2']; ring
    exact inner_self_eq_zero.mp hxx
  let A_eq : R3 ≃L[ℝ] R3 :=
    LinearEquiv.toContinuousLinearEquiv (LinearEquiv.ofBijective Llin ⟨hL_inj, LinearMap.surjective_of_injective hL_inj⟩)
  have houter : A_eq '' S' ⊆ unitCube := by
    rintro _ ⟨x, hx, rfl⟩ i; fin_cases i
    · change |inner ℝ (v t1) x| ≤ 1; exact hsupport t1 x hx
    · change |inner ℝ (v t2) x| ≤ 1; exact hsupport t2 x hx
    · change |inner ℝ (v t3) x| ≤ 1; exact hsupport t3 x hx
  have hinner : (fun z : R3 => ((9 : ℝ) / 10) • z) '' unitCube ⊆ A_eq '' S' := by
    refine convex_contains_box_of_corners (John.isConvexBody_image_linearEquiv hS' A_eq).2.1 (by norm_num) ?_
    intro s0 s1 s2 hs0 hs1 hs2
    let u : R3 := s0 • v t1 + s1 • v t2 + s2 • v t3
    have hs0sq : s0 * s0 = 1 := by rcases hs0 with rfl | rfl <;> norm_num
    have hs1sq : s1 * s1 = 1 := by rcases hs1 with rfl | rfl <;> norm_num
    have hs2sq : s2 * s2 = 1 := by rcases hs2 with rfl | rfl <;> norm_num
    -- Tight norm bound `‖u‖ ≤ 44/25`:
    have hu_norm : ‖u‖ ≤ (44 : ℝ) / 25 := by
      have hsq : ‖u‖ ^ 2 ≤ ((44 : ℝ) / 25) ^ 2 := by
        have hsq_eq : inner ℝ u u =
            (s0 * s0) + (s1 * s1) + (s2 * s2) +
            2 * (s0 * (s1 * inner ℝ (v t2) (v t1))) +
            2 * (s0 * (s2 * inner ℝ (v t3) (v t1)) + s1 * (s2 * inner ℝ (v t3) (v t2))) := by
          dsimp only [u]
          rw [inner_add_left, inner_add_left, inner_add_right, inner_add_right,
            inner_add_right, inner_add_right, inner_add_right, inner_add_right]
          simp only [real_inner_smul_left, real_inner_smul_right]
          simp only [real_inner_self_eq_norm_sq, hv_norm t1, hv_norm t2, hv_norm t3, one_pow]
          rw [real_inner_comm (v t2) (v t1), real_inner_comm (v t3) (v t1), real_inner_comm (v t3) (v t2)]
          ring
        have b12 : s0 * (s1 * inner ℝ (v t2) (v t1)) ≤ (11 : ℝ) / 10 * M := by
          have : |s0 * (s1 * inner ℝ (v t2) (v t1))| = |inner ℝ (v t2) (v t1)| := by
            rw [abs_mul, abs_mul]; rcases hs0 with rfl | rfl <;> rcases hs1 with rfl | rfl <;> simp
          exact (le_abs_self _).trans (this ▸ h12)
        have b1323 : s0 * (s2 * inner ℝ (v t3) (v t1)) + s1 * (s2 * inner ℝ (v t3) (v t2)) ≤ (17 : ℝ) / 4 * M := by
          have h1 : s0 * (s2 * inner ℝ (v t3) (v t1)) ≤ |inner ℝ (v t3) (v t1)| := by
            have : |s0 * (s2 * inner ℝ (v t3) (v t1))| = |inner ℝ (v t3) (v t1)| := by
              rw [abs_mul, abs_mul]; rcases hs0 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> simp
            exact (le_abs_self _).trans this.le
          have h2 : s1 * (s2 * inner ℝ (v t3) (v t2)) ≤ |inner ℝ (v t3) (v t2)| := by
            have : |s1 * (s2 * inner ℝ (v t3) (v t2))| = |inner ℝ (v t3) (v t2)| := by
              rw [abs_mul, abs_mul]; rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> simp
            exact (le_abs_self _).trans this.le
          linarith only [h1, h2, h312]
        rw [← real_inner_self_eq_norm_sq, hsq_eq, hs0sq, hs1sq, hs2sq]
        dsimp only [M] at b12 b1323 ⊢
        linarith only [b12, b1323]
      nlinarith only [hsq, norm_nonneg u]
    -- Sharp corner lower bound `F u ≥ 3 - (66/5) M`!
    have hF_ge : 3 - (66 : ℝ) / 5 * M ≤ F u := by
      have hdisj12_3 : Disjoint (A t1 ∪ A t2) (A t3) := Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩
      have hsub_u : ∑ i ∈ (A t1 ∪ A t2) ∪ A t3, c i * |inner ℝ (v i) u| ≤ F u :=
        Finset.sum_le_univ_sum_of_nonneg fun i => mul_nonneg (hc_pos i).le (abs_nonneg _)
      rw [Finset.sum_union hdisj12_3, Finset.sum_union hdisj12] at hsub_u
      have htri_u : ∀ (i : Fin r),
          |inner ℝ (v i) (v t1)| - |inner ℝ (v i) (v t2)| - |inner ℝ (v i) (v t3)| ≤ |inner ℝ (v i) u| ∧
          |inner ℝ (v i) (v t2)| - |inner ℝ (v i) (v t1)| - |inner ℝ (v i) (v t3)| ≤ |inner ℝ (v i) u| ∧
          |inner ℝ (v i) (v t3)| - |inner ℝ (v i) (v t1)| - |inner ℝ (v i) (v t2)| ≤ |inner ℝ (v i) u| := by
        intro i
        have hu_i : inner ℝ (v i) u = s0 * inner ℝ (v i) (v t1) + s1 * inner ℝ (v i) (v t2) + s2 * inner ℝ (v i) (v t3) := by
          dsimp only [u]; rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]
        have ha0 : |s0 * inner ℝ (v i) (v t1)| = |inner ℝ (v i) (v t1)| := by rw [abs_mul]; rcases hs0 with rfl | rfl <;> simp
        have ha1 : |s1 * inner ℝ (v i) (v t2)| = |inner ℝ (v i) (v t2)| := by rw [abs_mul]; rcases hs1 with rfl | rfl <;> simp
        have ha2 : |s2 * inner ℝ (v i) (v t3)| = |inner ℝ (v i) (v t3)| := by rw [abs_mul]; rcases hs2 with rfl | rfl <;> simp
        rw [hu_i]; refine ⟨?_, ?_, ?_⟩
        · have h1 := abs_add_le (s0 * inner ℝ (v i) (v t1) + s1 * inner ℝ (v i) (v t2) + s2 * inner ℝ (v i) (v t3))
            (-(s1 * inner ℝ (v i) (v t2) + s2 * inner ℝ (v i) (v t3)))
          have h2 : s0 * inner ℝ (v i) (v t1) + s1 * inner ℝ (v i) (v t2) + s2 * inner ℝ (v i) (v t3) +
              -(s1 * inner ℝ (v i) (v t2) + s2 * inner ℝ (v i) (v t3)) = s0 * inner ℝ (v i) (v t1) := by ring
          rw [h2, ha0, abs_neg] at h1
          have h3 := abs_add_le (s1 * inner ℝ (v i) (v t2)) (s2 * inner ℝ (v i) (v t3)); rw [ha1, ha2] at h3; linarith
        · have h1 := abs_add_le (s0 * inner ℝ (v i) (v t1) + s1 * inner ℝ (v i) (v t2) + s2 * inner ℝ (v i) (v t3))
            (-(s0 * inner ℝ (v i) (v t1) + s2 * inner ℝ (v i) (v t3)))
          have h2 : s0 * inner ℝ (v i) (v t1) + s1 * inner ℝ (v i) (v t2) + s2 * inner ℝ (v i) (v t3) +
              -(s0 * inner ℝ (v i) (v t1) + s2 * inner ℝ (v i) (v t3)) = s1 * inner ℝ (v i) (v t2) := by ring
          rw [h2, ha1, abs_neg] at h1
          have h3 := abs_add_le (s0 * inner ℝ (v i) (v t1)) (s2 * inner ℝ (v i) (v t3)); rw [ha0, ha2] at h3; linarith
        · have h1 := abs_add_le (s0 * inner ℝ (v i) (v t1) + s1 * inner ℝ (v i) (v t2) + s2 * inner ℝ (v i) (v t3))
            (-(s0 * inner ℝ (v i) (v t1) + s1 * inner ℝ (v i) (v t2)))
          have h2 : s0 * inner ℝ (v i) (v t1) + s1 * inner ℝ (v i) (v t2) + s2 * inner ℝ (v i) (v t3) +
              -(s0 * inner ℝ (v i) (v t1) + s1 * inner ℝ (v i) (v t2)) = s2 * inner ℝ (v i) (v t3) := by ring
          rw [h2, ha2, abs_neg] at h1
          have h3 := abs_add_le (s0 * inner ℝ (v i) (v t1)) (s1 * inner ℝ (v i) (v t2)); rw [ha0, ha1] at h3; linarith
      have h1 : (∑ i ∈ A t1, c i * |inner ℝ (v i) (v t1)|) -
          (∑ i ∈ A t1, c i * |inner ℝ (v i) (v t2)|) - (∑ i ∈ A t1, c i * |inner ℝ (v i) (v t3)|) ≤
          ∑ i ∈ A t1, c i * |inner ℝ (v i) u| := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum fun i _ => by nlinarith only [(htri_u i).1, hc_pos i]
      have h2 : (∑ i ∈ A t2, c i * |inner ℝ (v i) (v t2)|) -
          (∑ i ∈ A t2, c i * |inner ℝ (v i) (v t1)|) - (∑ i ∈ A t2, c i * |inner ℝ (v i) (v t3)|) ≤
          ∑ i ∈ A t2, c i * |inner ℝ (v i) u| := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum fun i _ => by nlinarith only [(htri_u i).2.1, hc_pos i]
      have h3 : (∑ i ∈ A t3, c i * |inner ℝ (v i) (v t3)|) -
          (∑ i ∈ A t3, c i * |inner ℝ (v i) (v t1)|) - (∑ i ∈ A t3, c i * |inner ℝ (v i) (v t2)|) ≤
          ∑ i ∈ A t3, c i * |inner ℝ (v i) u| := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum fun i _ => by nlinarith only [(htri_u i).2.2, hc_pos i]
      have hc1 := hcluster_lb t1 t2 t3 (by linarith [h12, hM_nn]) h13 hdisj23
      have hc2 := hcluster_lb t2 t1 t3 (by rw [real_inner_comm]; linarith [h12, hM_nn]) h23 hdisj13
      have hc3 := hcluster_lb t3 t1 t2 (by rw [real_inner_comm]; exact h13) (by rw [real_inner_comm]; exact h23) hdisj12
      linarith only [hsub_u, h1, h2, h3, hc1, hc2, hc3]
    obtain ⟨x, hxS, hxmax⟩ := hS'.1.exists_isMaxOn hS'_ne (continuous_id.inner (𝕜 := ℝ) continuous_const).continuousOn
    have hxu_eq : inner ℝ x u = supportFn S' u := le_antisymm
      (inner_le_supportFn hS'.1 hxS u)
      (by rw [supportFn_le_iff hS'.1 hS'_ne]; exact fun z hz => hxmax hz)
    have hxu_ge : 3 - (374 : ℝ) / 3750 ≤ inner ℝ x u := by
      have hg := hgap_R3 u
      have huM : M * ‖u‖ ≤ (44 : ℝ) / 25 * M := by dsimp only [M]; linarith only [hu_norm]
      dsimp only [M] at hF_ge huM hg; linarith only [hxu_eq, hF_ge, hg, huM]
    have hsum_eq : inner ℝ x u = s0 * inner ℝ (v t1) x + s1 * inner ℝ (v t2) x + s2 * inner ℝ (v t3) x := by
      rw [real_inner_comm]; dsimp only [u]; rw [inner_add_left, inner_add_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
    have hb0 : s0 * inner ℝ (v t1) x ≤ 1 := by have := abs_le.mp (hsupport t1 x hxS); rcases hs0 with rfl | rfl <;> linarith
    have hb1 : s1 * inner ℝ (v t2) x ≤ 1 := by have := abs_le.mp (hsupport t2 x hxS); rcases hs1 with rfl | rfl <;> linarith
    have hb2 : s2 * inner ℝ (v t3) x ≤ 1 := by have := abs_le.mp (hsupport t3 x hxS); rcases hs2 with rfl | rfl <;> linarith
    refine ⟨A_eq x, mem_image_of_mem A_eq hxS, ?_, ?_, ?_⟩
    · change s0 * inner ℝ (v t1) x ≥ (9 : ℝ) / 10; linarith only [hxu_ge, hsum_eq, hb1, hb2]
    · change s1 * inner ℝ (v t2) x ≥ (9 : ℝ) / 10; linarith only [hxu_ge, hsum_eq, hb0, hb2]
    · change s2 * inner ℝ (v t3) x ≥ (9 : ℝ) / 10; linarith only [hxu_ge, hsum_eq, hb0, hb1]
  exact ⟨A_eq, hinner, houter⟩

/-- **Step 2 (Two-Threshold Pythagorean Contact Clustering & `(9/10) • Q₃` Inclusion)**:
Every centrally symmetric convex body `S'` in John's position (`B³ ⊆ S'`, isotropic contact
decomposition) with `∫_{S²} h_{S'} dσ̃ > 3/2 - 3/(2·10⁸)` admits an invertible linear map `A`
with `(9/10) • unitCube ⊆ A '' S' ⊆ unitCube`. -/
theorem john_near_cube_of_high_mean_width_sharp {S' : Set R3}
    (hS' : IsConvexBody S')
    (hS'_sym : ∀ x ∈ S', -x ∈ S')
    (hB : Metric.closedBall (0 : R3) 1 ⊆ S')
    {r : ℕ} {v : Fin r → R3} {c : Fin r → ℝ}
    (hr : 3 ≤ r)
    (hv_norm : ∀ s : Fin r, ‖v s‖ = 1)
    (hc_pos : ∀ s : Fin r, 0 < c s)
    (hc_sum : ∑ s : Fin r, c s = 3)
    (hdecomp : ∀ x y : R3, inner ℝ x y = ∑ s : Fin r, c s * inner ℝ (v s) x * inner ℝ (v s) y)
    (hsupport : ∀ s : Fin r, ∀ x ∈ S', |inner ℝ (v s) x| ≤ 1)
    (hmean_gt : (3 : ℝ) / 2 - (3 : ℝ) / (2 * (10 : ℝ) ^ 8) < ∫ u : S2, supportFn S' u.1 ∂σSphere) :
    ∃ A : R3 ≃L[ℝ] R3,
      (fun z : R3 => ((9 : ℝ) / 10) • z) '' unitCube ⊆ A '' S' ∧
      A '' S' ⊆ unitCube := by
  have : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : R3) 1)
  have hS'_ne : S'.Nonempty := ⟨0, hB (Metric.mem_closedBall_self zero_le_one)⟩
  let F : R3 → ℝ := fun u => ∑ s : Fin r, c s * |inner ℝ (v s) u|
  have hpt : ∀ u : R3, supportFn S' u ≤ F u := by
    intro u; rw [supportFn_le_iff hS'.1 hS'_ne]; intro x hx
    rw [hdecomp x u]; refine Finset.sum_le_sum fun s _ => ?_
    have hcs := le_abs_self (inner ℝ (v s) x * inner ℝ (v s) u); rw [abs_mul] at hcs
    have hx_le := hsupport s x hx; have hc_le := (hc_pos s).le
    calc c s * inner ℝ (v s) x * inner ℝ (v s) u = c s * (inner ℝ (v s) x * inner ℝ (v s) u) := by ring
      _ ≤ c s * (|inner ℝ (v s) x| * |inner ℝ (v s) u|) := mul_le_mul_of_nonneg_left hcs hc_le
      _ ≤ c s * (1 * |inner ℝ (v s) u|) := by gcongr
      _ = c s * |inner ℝ (v s) u| := by ring
  have hS'_rad : ∀ x ∈ S', ‖x‖ ≤ (17321 : ℝ) / 10000 := fun x hx => by
    have hsq : ‖x‖ ^ 2 ≤ 3 := by
      rw [← real_inner_self_eq_norm_sq, hdecomp x x]
      calc ∑ s : Fin r, c s * inner ℝ (v s) x * inner ℝ (v s) x
          = ∑ s : Fin r, c s * (inner ℝ (v s) x) ^ 2 := Finset.sum_congr rfl fun s _ => by ring
        _ ≤ ∑ s : Fin r, c s * 1 := Finset.sum_le_sum fun s _ => by
            have hle := hsupport s x hx
            have hsq1 : (inner ℝ (v s) x) ^ 2 ≤ 1 := by
              have := mul_self_le_mul_self (abs_nonneg _) hle; rwa [mul_one, ← sq, sq_abs] at this
            exact mul_le_mul_of_nonneg_left hsq1 (hc_pos s).le
        _ = 3 := by simp [hc_sum]
    nlinarith [norm_nonneg x]
  have hint_h : Integrable (fun u : S2 => supportFn S' u.1) σSphere :=
    ((supportFn_continuous hS'.1 hS'_ne).comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_term : ∀ s : Fin r, Integrable (fun u : S2 => c s * |inner ℝ (v s) u.1|) σSphere := fun s =>
    (continuous_const.mul (continuous_abs.comp (continuous_const.inner (𝕜 := ℝ) continuous_subtype_val))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_F : Integrable (fun u : S2 => F u.1) σSphere :=
    (continuous_finsetSum _ fun s _ =>
      continuous_const.mul (continuous_abs.comp (continuous_const.inner (𝕜 := ℝ) continuous_subtype_val))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hInt_F : ∫ u : S2, F u.1 ∂σSphere = 3 / 2 := by
    dsimp only [F]; rw [integral_finsetSum _ fun s _ => hint_term s]
    have hterm : ∀ s : Fin r, ∫ u : S2, c s * |inner ℝ (v s) u.1| ∂σSphere = c s * (1 / 2) := fun s => by
      rw [integral_const_mul, integral_abs_inner_σSphere (hv_norm s)]
    simp_rw [hterm, ← Finset.sum_mul, hc_sum]; norm_num
  have hg_lt : ∀ u : S2, F u.1 - supportFn S' u.1 < (1 : ℝ) / 150 :=
    sphere_sup_lt_1_150 hS' hS'_ne hS'_sym hS'_rad hc_pos hpt
      (by rw [integral_sub hint_F hint_h, hInt_F]; linarith)
  exact john_near_cube_from_sup_gap hS' hB hr hv_norm hc_pos hc_sum hdecomp hsupport hg_lt

/-- **Theorem 3 (Illumination Form, `I_S > 3/2 - 3/(2·10⁸)`)**. -/
theorem high_mean_width_sharp_illumination {K : Set R3} (hK : IsConvexBody K)
    (h_not_para : ¬ IsParallelepiped K)
    (hB : Metric.closedBall (0 : R3) 1 ⊆ halvedDiff K)
    {r : ℕ} {v : Fin r → R3} {c : Fin r → ℝ}
    (hr : 3 ≤ r)
    (hv_norm : ∀ s : Fin r, ‖v s‖ = 1)
    (hc_pos : ∀ s : Fin r, 0 < c s)
    (hc_sum : ∑ s : Fin r, c s = 3)
    (hdecomp : ∀ x y : R3, inner ℝ x y = ∑ s : Fin r, c s * inner ℝ (v s) x * inner ℝ (v s) y)
    (hsupport : ∀ s : Fin r, ∀ x ∈ halvedDiff K, |inner ℝ (v s) x| ≤ 1)
    (hmean_gt : (3 : ℝ) / 2 - (3 : ℝ) / (2 * (10 : ℝ) ^ 8) <
      ∫ u : S2, supportFn (halvedDiff K) u.1 ∂σSphere) :
    ∃ (d : Fin 7 → R3), (∀ i, d i ≠ 0) ∧
      ∀ x ∈ frontier K, ∃ i : Fin 7, Illuminates K (d i) x := by
  have hS : IsConvexBody (halvedDiff K) := John.halvedDiff_isConvexBody hK
  have hS_sym : ∀ x ∈ halvedDiff K, -x ∈ halvedDiff K := by
    rintro x ⟨a, ha, b, hb, rfl⟩; exact ⟨b, hb, a, ha, by simp [smul_sub]⟩
  obtain ⟨A, hS_in, hS_out⟩ :=
    john_near_cube_of_high_mean_width_sharp hS hS_sym hB hr hv_norm hc_pos hc_sum hdecomp hsupport hmean_gt
  exact diff_body_9_10_illumination hK h_not_para A hS_in hS_out

/-- **Theorem 3 (Covering Form `c(K) ≤ 7`, `I_S > 3/2 - 3/(2·10⁸)`)**. -/
theorem high_mean_width_sharp_c7 {K : Set R3} (hK : IsConvexBody K)
    (h_not_para : ¬ IsParallelepiped K)
    (hB : Metric.closedBall (0 : R3) 1 ⊆ halvedDiff K)
    {r : ℕ} {v : Fin r → R3} {c : Fin r → ℝ}
    (hr : 3 ≤ r)
    (hv_norm : ∀ s : Fin r, ‖v s‖ = 1)
    (hc_pos : ∀ s : Fin r, 0 < c s)
    (hc_sum : ∑ s : Fin r, c s = 3)
    (hdecomp : ∀ x y : R3, inner ℝ x y = ∑ s : Fin r, c s * inner ℝ (v s) x * inner ℝ (v s) y)
    (hsupport : ∀ s : Fin r, ∀ x ∈ halvedDiff K, |inner ℝ (v s) x| ≤ 1)
    (hmean_gt : (3 : ℝ) / 2 - (3 : ℝ) / (2 * (10 : ℝ) ^ 8) <
      ∫ u : S2, supportFn (halvedDiff K) u.1 ∂σSphere) :
    ∃ (ρ : ℝ), 0 < ρ ∧ ρ < 1 ∧ ∃ (w : Fin 7 → R3),
      K ⊆ ⋃ i : Fin 7, (fun x => ρ • x + w i) '' K := by
  have hS : IsConvexBody (halvedDiff K) := John.halvedDiff_isConvexBody hK
  have hS_sym : ∀ x ∈ halvedDiff K, -x ∈ halvedDiff K := by
    rintro x ⟨a, ha, b, hb, rfl⟩; exact ⟨b, hb, a, ha, by simp [smul_sub]⟩
  obtain ⟨A, hS_in, hS_out⟩ :=
    john_near_cube_of_high_mean_width_sharp hS hS_sym hB hr hv_norm hc_pos hc_sum hdecomp hsupport hmean_gt
  exact diff_body_9_10_c7 hK h_not_para A hS_in hS_out

end
end SharpNearCube
end Hadwiger3D
