import Mathlib
import Solution.Interfaces
import Solution.Spherical.Applications
import Solution.JohnMeanWidth
import Solution.John.Parallelepiped
import Solution.NearCube.EdgeMergeRigidity

open Set Metric Finset MeasureTheory
open scoped Topology BigOperators

namespace Hadwiger3D
namespace NearCube

noncomputable section

/-! ### Theorem III: Quantitative John Stability & High Mean-Width `c(K) ≤ 7` (`I_S > 3/2 - 10⁻¹²`) -/

/-- **Step 1 (Spherical Cap `L∞`-from-`L¹` Bound on `S²`)**:
If `g : S2 → ℝ` is nonnegative, `5`-Lipschitz (`|g u - g v| ≤ 5 * dist u.1 v.1`), and satisfies
`∫ u : S2, g u ∂σSphere < 1 / 10^12`, then `g u < 1 / 1040` for EVERY `u : S2`. -/
lemma sphere_sup_lt_of_integral_lt {g : S2 → ℝ}
    (hg_nonneg : ∀ u : S2, 0 ≤ g u)
    (hg_lip : ∀ u v : S2, |g u - g v| ≤ 5 * dist u.1 v.1)
    (hg_int : ∫ u : S2, g u ∂σSphere < (1 : ℝ) / (10 : ℝ) ^ 12) :
    ∀ u : S2, g u < (1 : ℝ) / 1040 := by
  have : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : R3) 1)
  have hg_cont : Continuous g := by
    rw [Metric.continuous_iff]
    intro u ε hε
    refine ⟨ε / 5, by positivity, fun v hv => ?_⟩
    rw [Real.dist_eq]
    have h1 := hg_lip v u
    have h2 : dist v.1 u.1 < ε / 5 := hv
    linarith
  have hg_integrable : Integrable g σSphere :=
    hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  intro u₀
  by_contra hge
  push Not at hge
  -- On the cap `C = {u : S2 | dist u.1 u₀.1 ≤ 1 / 10400}`, `g u ≥ 1 / 2080`!
  let δ : ℝ := (1 : ℝ) / 10400
  let C : Set S2 := {u : S2 | dist u.1 u₀.1 ≤ δ}
  have hC_closed : IsClosed C :=
    isClosed_le ((continuous_subtype_val).dist continuous_const) continuous_const
  have hC_meas : MeasurableSet C := hC_closed.measurableSet
  have hC_area : σSphere C = ENNReal.ofReal (δ ^ 2 / 4) :=
    σSphere_cap_eq u₀ (by dsimp only [δ]; norm_num) (by dsimp only [δ]; norm_num)
  have hC_real : σSphere.real C = δ ^ 2 / 4 := by
    rw [Measure.real, hC_area, ENNReal.toReal_ofReal (by dsimp only [δ]; positivity)]
  have hg_on_C : ∀ u ∈ C, (1 : ℝ) / 2080 ≤ g u := fun u hu => by
    have hlip := hg_lip u₀ u
    have hdist : dist u₀.1 u.1 ≤ δ := by rw [dist_comm]; exact hu
    have hsub := (abs_le.mp hlip).2
    dsimp only [δ] at hdist
    linarith
  have hlower : ((1 : ℝ) / 2080) * (δ ^ 2 / 4) ≤ ∫ u : S2, g u ∂σSphere := by
    have hstep1 : ∫ u : S2, C.indicator (fun _ => ((1 : ℝ) / 2080 : ℝ)) u ∂σSphere ≤
        ∫ u : S2, g u ∂σSphere := by
      refine integral_mono ?_ hg_integrable fun u => ?_
      · exact (integrable_const _).indicator hC_meas
      · by_cases hu : u ∈ C
        · simp only [Set.indicator_of_mem hu]; exact hg_on_C u hu
        · simp only [Set.indicator_of_notMem hu]; exact hg_nonneg u
    have hstep2 : ∫ u : S2, C.indicator (fun _ => ((1 : ℝ) / 2080 : ℝ)) u ∂σSphere =
        ((1 : ℝ) / 2080) * σSphere.real C := by
      rw [integral_indicator_const _ hC_meas, smul_eq_mul, mul_comm]
    rw [hstep2, hC_real] at hstep1
    exact hstep1
  -- Arithmetic: `(1/2080) * ((1/10400)^2 / 4) = 1 / (800 * 1040^3) = 1 / 899,891,200,000 > 1 / 10^12`!
  dsimp only [δ] at hlower
  norm_num at hlower hg_int
  linarith

/-- **Step 2 (Linear-in-`M` John Contact Clustering & Cube Inclusion)**:
Given a symmetric convex body `S'` in John's position (`B³ ⊆ S'`, isotropic contact decomposition
`∑ c_s v_s ⊗ v_s = I_3`, `|⟨v_s, x⟩| ≤ 1` on `S'`) whose mean half-width satisfies
`∫ u : S2, supportFn S' u.1 ∂σSphere > 3 / 2 - 1 / 10^12`, there exists an invertible continuous
linear map `A : R3 ≃L[ℝ] R3` such that
`(39 / 40) • unitCube ⊆ A '' S' ⊆ unitCube`. -/
theorem john_near_cube_of_high_mean_width {S' : Set R3}
    (hS' : IsConvexBody S')
    (hB : Metric.closedBall (0 : R3) 1 ⊆ S')
    {r : ℕ} {v : Fin r → R3} {c : Fin r → ℝ}
    (hr : 3 ≤ r)
    (hv_norm : ∀ s : Fin r, ‖v s‖ = 1)
    (hc_pos : ∀ s : Fin r, 0 < c s)
    (hc_sum : ∑ s : Fin r, c s = 3)
    (hdecomp : ∀ x y : R3, inner ℝ x y = ∑ s : Fin r, c s * inner ℝ (v s) x * inner ℝ (v s) y)
    (hsupport : ∀ s : Fin r, ∀ x ∈ S', |inner ℝ (v s) x| ≤ 1)
    (hmean_gt : (3 : ℝ) / 2 - (1 : ℝ) / (10 : ℝ) ^ 12 < ∫ u : S2, supportFn S' u.1 ∂σSphere) :
    ∃ A : R3 ≃L[ℝ] R3,
      (fun z : R3 => ((39 : ℝ) / 40) • z) '' unitCube ⊆ A '' S' ∧
      A '' S' ⊆ unitCube := by
  have : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : R3) 1)
  have hS'_ne : S'.Nonempty := ⟨0, hB (Metric.mem_closedBall_self zero_le_one)⟩
  let F : R3 → ℝ := fun u => ∑ s : Fin r, c s * |inner ℝ (v s) u|
  -- Pointwise bound `supportFn S' u ≤ F u` and integral `∫ F = 3 / 2`.
  have hpt : ∀ u : R3, supportFn S' u ≤ F u := by
    intro u
    rw [supportFn_le_iff hS'.1 hS'_ne]
    intro x hx
    rw [hdecomp x u]
    refine Finset.sum_le_sum fun s _ => ?_
    have hcs := le_abs_self (inner ℝ (v s) x * inner ℝ (v s) u)
    rw [abs_mul] at hcs
    have hx_le : |inner ℝ (v s) x| ≤ 1 := hsupport s x hx
    have hc_le : 0 ≤ c s := (hc_pos s).le
    calc c s * inner ℝ (v s) x * inner ℝ (v s) u
        = c s * (inner ℝ (v s) x * inner ℝ (v s) u) := by ring
      _ ≤ c s * (|inner ℝ (v s) x| * |inner ℝ (v s) u|) := mul_le_mul_of_nonneg_left hcs hc_le
      _ ≤ c s * (1 * |inner ℝ (v s) u|) := by gcongr
      _ = c s * |inner ℝ (v s) u| := by ring
  have hcont_h : Continuous (fun u : S2 => supportFn S' u.1) :=
    (supportFn_continuous hS'.1 hS'_ne).comp continuous_subtype_val
  have hcont_F : Continuous (fun u : S2 => F u.1) :=
    continuous_finsetSum _ fun s _ =>
      continuous_const.mul
        (continuous_abs.comp (continuous_const.inner (𝕜 := ℝ) continuous_subtype_val))
  have hint_h : Integrable (fun u : S2 => supportFn S' u.1) σSphere :=
    hcont_h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_term : ∀ s : Fin r, Integrable (fun u : S2 => c s * |inner ℝ (v s) u.1|) σSphere :=
    fun s =>
      (continuous_const.mul
        (continuous_abs.comp (continuous_const.inner (𝕜 := ℝ) continuous_subtype_val))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hint_F : Integrable (fun u : S2 => F u.1) σSphere :=
    hcont_F.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hInt_F : ∫ u : S2, F u.1 ∂σSphere = 3 / 2 := by
    dsimp only [F]
    rw [integral_finsetSum _ fun s _ => hint_term s]
    have hterm : ∀ s : Fin r, ∫ u : S2, c s * |inner ℝ (v s) u.1| ∂σSphere = c s * (1 / 2) := fun s => by
      rw [integral_const_mul, integral_abs_inner_σSphere (hv_norm s)]
    simp_rw [hterm, ← Finset.sum_mul, hc_sum]; norm_num
  -- Every `x ∈ S'` has `‖x‖ ≤ 2` (in fact `‖x‖ ≤ √3`), so `supportFn S'` is `2`-Lipschitz and `F` is `3`-Lipschitz!
  have hS'_rad : ∀ x ∈ S', ‖x‖ ≤ 2 := fun x hx => by
    have hsq : ‖x‖ ^ 2 ≤ 3 := by
      rw [← real_inner_self_eq_norm_sq, hdecomp x x]
      calc ∑ s : Fin r, c s * inner ℝ (v s) x * inner ℝ (v s) x
          = ∑ s : Fin r, c s * (inner ℝ (v s) x) ^ 2 := Finset.sum_congr rfl fun s _ => by ring
        _ ≤ ∑ s : Fin r, c s * 1 := Finset.sum_le_sum fun s _ => by
            have hle : |inner ℝ (v s) x| ≤ 1 := hsupport s x hx
            have hsq1 : (inner ℝ (v s) x) ^ 2 ≤ 1 := by
              have := mul_self_le_mul_self (abs_nonneg _) hle
              rwa [mul_one, ← sq, sq_abs] at this
            exact mul_le_mul_of_nonneg_left hsq1 (hc_pos s).le
        _ = 3 := by simp [hc_sum]
    nlinarith [norm_nonneg x]
  have hh_lip : ∀ u w : R3, |supportFn S' u - supportFn S' w| ≤ 2 * ‖u - w‖ := by
    have hle1 : ∀ u w : R3, supportFn S' u - supportFn S' w ≤ 2 * ‖u - w‖ := fun u w => by
      obtain ⟨x, hxS, hxu⟩ := hS'.1.exists_isMaxOn hS'_ne
        (continuous_id.inner (𝕜 := ℝ) continuous_const).continuousOn
      have hmax : supportFn S' u = inner ℝ x u := by
        apply le_antisymm
        · rw [supportFn_le_iff hS'.1 hS'_ne]; exact fun z hz => hxu hz
        · exact inner_le_supportFn hS'.1 hxS u
      have hmin : inner ℝ x w ≤ supportFn S' w := inner_le_supportFn hS'.1 hxS w
      have hcs : inner ℝ x (u - w) ≤ ‖x‖ * ‖u - w‖ := real_inner_le_norm x (u - w)
      rw [inner_sub_right] at hcs
      have hx2 := hS'_rad x hxS
      have : 0 ≤ ‖u - w‖ := norm_nonneg _
      nlinarith
    intro u w; rw [abs_le]
    exact ⟨by have := hle1 w u; rw [norm_sub_rev] at this; linarith, hle1 u w⟩
  have hF_lip : ∀ u w : R3, |F u - F w| ≤ 3 * ‖u - w‖ := by
    intro u w
    dsimp only [F]
    rw [← Finset.sum_sub_distrib]
    calc |∑ s : Fin r, (c s * |inner ℝ (v s) u| - c s * |inner ℝ (v s) w|)|
        ≤ ∑ s : Fin r, abs (c s * |inner ℝ (v s) u| - c s * |inner ℝ (v s) w|) :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s : Fin r, c s * ‖u - w‖ := Finset.sum_le_sum fun s _ => by
          rw [← mul_sub, abs_mul, abs_of_pos (hc_pos s)]
          refine mul_le_mul_of_nonneg_left ?_ (hc_pos s).le
          calc abs (|inner ℝ (v s) u| - |inner ℝ (v s) w|)
              ≤ |inner ℝ (v s) u - inner ℝ (v s) w| := abs_abs_sub_abs_le_abs_sub _ _
            _ = |inner ℝ (v s) (u - w)| := by rw [inner_sub_right]
            _ ≤ ‖v s‖ * ‖u - w‖ := abs_real_inner_le_norm _ _
            _ = ‖u - w‖ := by rw [hv_norm s, one_mul]
      _ = 3 * ‖u - w‖ := by rw [← Finset.sum_mul, hc_sum]
  -- Apply Step 1 (`sphere_sup_lt_of_integral_lt`) to `g u = F u.1 - supportFn S' u.1`!
  let g : S2 → ℝ := fun u => F u.1 - supportFn S' u.1
  have hg_lt : ∀ u : S2, g u < (1 : ℝ) / 1040 := by
    refine sphere_sup_lt_of_integral_lt (fun u => sub_nonneg.mpr (hpt u.1)) ?_ ?_
    · intro u w
      have hid : g u - g w = (F u.1 - F w.1) - (supportFn S' u.1 - supportFn S' w.1) := by
        dsimp only [g]; ring
      rw [hid, dist_eq_norm]
      calc |(F u.1 - F w.1) - (supportFn S' u.1 - supportFn S' w.1)|
          ≤ |F u.1 - F w.1| + |supportFn S' u.1 - supportFn S' w.1| := abs_sub _ _
        _ ≤ 3 * ‖u.1 - w.1‖ + 2 * ‖u.1 - w.1‖ := add_le_add (hF_lip _ _) (hh_lip _ _)
        _ = 5 * ‖u.1 - w.1‖ := by ring
    · dsimp only [g]
      rw [integral_sub hint_F hint_h, hInt_F]
      linarith
  let M : ℝ := (1 : ℝ) / 1040
  have hM_nn : 0 ≤ M := by dsimp only [M]; norm_num
  -- Homogeneity: for any `u : R3`, `F u - supportFn S' u ≤ M * ‖u‖`!
  have hgap_R3 : ∀ u : R3, F u - supportFn S' u ≤ M * ‖u‖ := by
    intro u
    by_cases hu : u = 0
    · subst hu
      have h0S : supportFn S' 0 = 0 := by
        apply le_antisymm
        · rw [supportFn_le_iff hS'.1 hS'_ne]; intro x _; simp
        · exact (inner_le_supportFn hS'.1 (hB (Metric.mem_closedBall_self zero_le_one)) 0).trans_eq' (by simp)
      simp [F, h0S]
    · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      let u0 : S2 := ⟨‖u‖⁻¹ • u, by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']⟩
      have hu_eq : u = ‖u‖ • u0.1 := by simp [u0, smul_smul, mul_inv_cancel₀ hpos.ne']
      have hF_hom : F u = ‖u‖ * F u0.1 := by
        conv_lhs => rw [hu_eq]
        dsimp only [F]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by
          rw [real_inner_smul_right, abs_mul, abs_of_pos hpos]; ring
      have hh_hom : supportFn S' u = ‖u‖ * supportFn S' u0.1 := by
        conv_lhs => rw [hu_eq]
        exact supportFn_smul_nonneg hS'.1 hS'_ne hpos.le u0.1
      rw [hF_hom, hh_hom, ← mul_sub]
      have hlt : F u0.1 - supportFn S' u0.1 ≤ M := (hg_lt u0).le
      nlinarith only [hpos, hlt]
  -- Step 2: Cluster estimates for ANY contact point `t : Fin r`!
  let A : Fin r → Finset (Fin r) := fun t => Finset.univ.filter (fun i => (3 : ℝ) / 4 ≤ |inner ℝ (v i) (v t)|)
  let B : Fin r → Finset (Fin r) := fun t => Finset.univ.filter (fun i => |inner ℝ (v i) (v t)| < (3 : ℝ) / 4)
  have hkey_t : ∀ t : Fin r,
      ∑ i : Fin r, c i * |inner ℝ (v i) (v t)| * (1 - |inner ℝ (v i) (v t)|) ≤ M := by
    intro t
    have hvt_supp : supportFn S' (v t) = 1 := by
      apply le_antisymm
      · rw [supportFn_le_iff hS'.1 hS'_ne]; intro x hx; rw [real_inner_comm]
        exact (le_abs_self _).trans (hsupport t x hx)
      · have hmem : v t ∈ S' := hB (by rw [Metric.mem_closedBall, dist_zero_right, hv_norm t])
        calc (1 : ℝ) = inner ℝ (v t) (v t) := by rw [real_inner_self_eq_norm_sq, hv_norm t, one_pow]
          _ ≤ supportFn S' (v t) := inner_le_supportFn hS'.1 hmem (v t)
    have hsq_t : ∑ i : Fin r, c i * |inner ℝ (v i) (v t)| ^ 2 = 1 := by
      have h1 := hdecomp (v t) (v t)
      rw [real_inner_self_eq_norm_sq, hv_norm t, one_pow] at h1
      calc ∑ i : Fin r, c i * |inner ℝ (v i) (v t)| ^ 2
          = ∑ i : Fin r, c i * inner ℝ (v i) (v t) * inner ℝ (v i) (v t) :=
            Finset.sum_congr rfl fun i _ => by rw [sq_abs]; ring
        _ = 1 := h1.symm
    have hsub : ∑ i : Fin r, c i * |inner ℝ (v i) (v t)| * (1 - |inner ℝ (v i) (v t)|) =
        F (v t) - 1 := by
      conv_rhs => rw [← hsq_t]
      dsimp only [F]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hgap := hgap_R3 (v t)
    rw [hvt_supp, hv_norm t, mul_one] at hgap
    linarith
  have hterm_nn : ∀ t i : Fin r, 0 ≤ c i * |inner ℝ (v i) (v t)| * (1 - |inner ℝ (v i) (v t)|) := by
    intro t i
    have hle1 : |inner ℝ (v i) (v t)| ≤ 1 := by
      calc |inner ℝ (v i) (v t)| ≤ ‖v i‖ * ‖v t‖ := abs_real_inner_le_norm _ _
        _ = 1 := by rw [hv_norm i, hv_norm t, mul_one]
    exact mul_nonneg (mul_nonneg (hc_pos i).le (abs_nonneg _)) (sub_nonneg.mpr hle1)
  have hB_abs_le : ∀ t : Fin r, ∑ i ∈ B t, c i * |inner ℝ (v i) (v t)| ≤ 4 * M := by
    intro t
    have h1 : ∑ i ∈ B t, c i * |inner ℝ (v i) (v t)| ≤
        4 * ∑ i ∈ B t, c i * |inner ℝ (v i) (v t)| * (1 - |inner ℝ (v i) (v t)|) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      simp only [B, Finset.mem_filter] at hi
      have hci : 0 ≤ c i * |inner ℝ (v i) (v t)| := mul_nonneg (hc_pos i).le (abs_nonneg _)
      nlinarith
    have h2 : ∑ i ∈ B t, c i * |inner ℝ (v i) (v t)| * (1 - |inner ℝ (v i) (v t)|) ≤
        ∑ i : Fin r, c i * |inner ℝ (v i) (v t)| * (1 - |inner ℝ (v i) (v t)|) :=
      Finset.sum_le_univ_sum_of_nonneg (hterm_nn t)
    linarith [hkey_t t]
  have hB_sq_le : ∀ t : Fin r, ∑ i ∈ B t, c i * |inner ℝ (v i) (v t)| ^ 2 ≤ 4 * M := by
    intro t
    calc ∑ i ∈ B t, c i * |inner ℝ (v i) (v t)| ^ 2
        ≤ ∑ i ∈ B t, c i * |inner ℝ (v i) (v t)| := Finset.sum_le_sum fun i hi => by
          simp only [B, Finset.mem_filter] at hi
          have : |inner ℝ (v i) (v t)| ^ 2 ≤ |inner ℝ (v i) (v t)| := by
            nlinarith [abs_nonneg (inner ℝ (v i) (v t))]
          exact mul_le_mul_of_nonneg_left this (hc_pos i).le
      _ ≤ 4 * M := hB_abs_le t
  have hA_sq_ge : ∀ t : Fin r, 1 - 4 * M ≤ ∑ i ∈ A t, c i * |inner ℝ (v i) (v t)| ^ 2 := by
    intro t
    have hsq_t : ∑ i : Fin r, c i * |inner ℝ (v i) (v t)| ^ 2 = 1 := by
      have h1 := hdecomp (v t) (v t)
      rw [real_inner_self_eq_norm_sq, hv_norm t, one_pow] at h1
      calc ∑ i : Fin r, c i * |inner ℝ (v i) (v t)| ^ 2
          = ∑ i : Fin r, c i * inner ℝ (v i) (v t) * inner ℝ (v i) (v t) :=
            Finset.sum_congr rfl fun i _ => by rw [sq_abs]; ring
        _ = 1 := h1.symm
    have hdisj : Disjoint (A t) (B t) :=
      Finset.disjoint_filter.mpr fun i _ h1 h2 => not_lt.mpr h1 h2
    have hunion : A t ∪ B t = Finset.univ := by
      ext i; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact le_or_gt _ _
    have hsplit : ∑ i : Fin r, c i * |inner ℝ (v i) (v t)| ^ 2 =
        (∑ i ∈ A t, c i * |inner ℝ (v i) (v t)| ^ 2) + (∑ i ∈ B t, c i * |inner ℝ (v i) (v t)| ^ 2) := by
      rw [← hunion, Finset.sum_union hdisj]
    linarith [hB_sq_le t]
  have hA_sum_le : ∀ t : Fin r, ∑ i ∈ A t, c i ≤ 1 + (8 : ℝ) / 3 * M := by
    intro t
    have hdiff : ∑ i ∈ A t, c i * (1 - |inner ℝ (v i) (v t)| ^ 2) ≤ (8 : ℝ) / 3 * M := by
      have h1 : ∑ i ∈ A t, c i * (1 - |inner ℝ (v i) (v t)| ^ 2) ≤
          ((8 : ℝ) / 3) * ∑ i ∈ A t, c i * |inner ℝ (v i) (v t)| * (1 - |inner ℝ (v i) (v t)|) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi => ?_
        simp only [A, Finset.mem_filter] at hi
        have hle1 : |inner ℝ (v i) (v t)| ≤ 1 := by
          calc |inner ℝ (v i) (v t)| ≤ ‖v i‖ * ‖v t‖ := abs_real_inner_le_norm _ _
            _ = 1 := by rw [hv_norm i, hv_norm t, mul_one]
        have hci : 0 < c i := hc_pos i
        have hfac : 1 - |inner ℝ (v i) (v t)| ^ 2 = (1 + |inner ℝ (v i) (v t)|) * (1 - |inner ℝ (v i) (v t)|) := by ring
        rw [hfac]
        have hmul : 0 ≤ c i * (1 - |inner ℝ (v i) (v t)|) := mul_nonneg hci.le (sub_nonneg.mpr hle1)
        nlinarith only [hi.2, hle1, hmul]
      have h2 := Finset.sum_le_univ_sum_of_nonneg (hterm_nn t) (s := A t)
      calc ∑ i ∈ A t, c i * (1 - |inner ℝ (v i) (v t)| ^ 2)
          ≤ ((8 : ℝ) / 3) * ∑ i ∈ A t, c i * |inner ℝ (v i) (v t)| * (1 - |inner ℝ (v i) (v t)|) := h1
        _ ≤ ((8 : ℝ) / 3) * ∑ i : Fin r, c i * |inner ℝ (v i) (v t)| * (1 - |inner ℝ (v i) (v t)|) :=
            mul_le_mul_of_nonneg_left h2 (by norm_num)
        _ ≤ ((8 : ℝ) / 3) * M := mul_le_mul_of_nonneg_left (hkey_t t) (by norm_num)
    have hsq_le : ∑ i ∈ A t, c i * |inner ℝ (v i) (v t)| ^ 2 ≤ 1 := by
      have hsq_t : ∑ i : Fin r, c i * |inner ℝ (v i) (v t)| ^ 2 = 1 := by
        have h1 := hdecomp (v t) (v t)
        rw [real_inner_self_eq_norm_sq, hv_norm t, one_pow] at h1
        calc ∑ i : Fin r, c i * |inner ℝ (v i) (v t)| ^ 2
            = ∑ i : Fin r, c i * inner ℝ (v i) (v t) * inner ℝ (v i) (v t) :=
              Finset.sum_congr rfl fun i _ => by rw [sq_abs]; ring
          _ = 1 := h1.symm
      calc ∑ i ∈ A t, c i * |inner ℝ (v i) (v t)| ^ 2
          ≤ ∑ i : Fin r, c i * |inner ℝ (v i) (v t)| ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun i => mul_nonneg (hc_pos i).le (sq_nonneg _)
        _ = 1 := hsq_t
    have hid : ∑ i ∈ A t, c i =
        (∑ i ∈ A t, c i * |inner ℝ (v i) (v t)| ^ 2) + ∑ i ∈ A t, c i * (1 - |inner ℝ (v i) (v t)| ^ 2) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  -- Pick 3 nearly orthonormal contact indices `t1, t2, t3 : Fin r`!
  let t1 : Fin r := ⟨0, by omega⟩
  have hB1_wt : 2 - (8 : ℝ) / 3 * M ≤ ∑ i ∈ B t1, c i := by
    have hdisj : Disjoint (A t1) (B t1) :=
      Finset.disjoint_filter.mpr fun i _ h1 h2 => not_lt.mpr h1 h2
    have hunion : A t1 ∪ B t1 = Finset.univ := by
      ext i; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact le_or_gt _ _
    have hsplit : ∑ i : Fin r, c i = (∑ i ∈ A t1, c i) + (∑ i ∈ B t1, c i) := by
      rw [← hunion, Finset.sum_union hdisj]
    linarith [hc_sum, hA_sum_le t1]
  have ht2_ex : ∃ t2 ∈ B t1, |inner ℝ (v t2) (v t1)| ≤ 3 * M := by
    by_contra hall; push Not at hall
    have hgt : 3 * M * ∑ i ∈ B t1, c i ≤ ∑ i ∈ B t1, c i * |inner ℝ (v i) (v t1)| := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi => by
        have := (hall i hi).le; nlinarith [hc_pos i]
    have hB1_pos : (3 : ℝ) / 2 ≤ ∑ i ∈ B t1, c i := by dsimp only [M] at hB1_wt ⊢; linarith
    have := hB_abs_le t1
    dsimp only [M] at hgt hB1_pos this; linarith
  obtain ⟨t2, ht2B1, h12⟩ := ht2_ex
  let B12 : Finset (Fin r) := B t1 ∩ B t2
  have hB12_wt : 1 - (16 : ℝ) / 3 * M ≤ ∑ i ∈ B12, c i := by
    have hsub : Finset.univ ⊆ A t1 ∪ A t2 ∪ B12 := fun i _ => by
      simp only [A, B, B12, Finset.mem_union, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases le_or_gt ((3 : ℝ) / 4) |inner ℝ (v i) (v t1)| with h1 | h1
      · left; left; exact h1
      · rcases le_or_gt ((3 : ℝ) / 4) |inner ℝ (v i) (v t2)| with h2 | h2
        · left; right; exact h2
        · right; exact ⟨h1, h2⟩
    have hle1 : (3 : ℝ) ≤ ∑ i ∈ A t1 ∪ A t2 ∪ B12, c i := by
      rw [← hc_sum]; exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => (hc_pos i).le
    have hsum_union_le : ∀ s1 s2 : Finset (Fin r),
        ∑ i ∈ s1 ∪ s2, c i ≤ (∑ i ∈ s1, c i) + ∑ i ∈ s2, c i := fun s1 s2 => by
      have h1 := Finset.sum_union_inter (s₁ := s1) (s₂ := s2) (f := c)
      have hnn : 0 ≤ ∑ i ∈ s1 ∩ s2, c i := Finset.sum_nonneg fun i _ => (hc_pos i).le
      linarith
    have hle2 : ∑ i ∈ A t1 ∪ A t2 ∪ B12, c i ≤ (∑ i ∈ A t1, c i) + (∑ i ∈ A t2, c i) + ∑ i ∈ B12, c i := by
      linarith [hsum_union_le (A t1 ∪ A t2) B12, hsum_union_le (A t1) (A t2)]
    linarith [hA_sum_le t1, hA_sum_le t2]
  have ht3_ex : ∃ t3 ∈ B12, |inner ℝ (v t3) (v t1)| + |inner ℝ (v t3) (v t2)| ≤ 9 * M := by
    by_contra hall; push Not at hall
    have hgt : 9 * M * ∑ i ∈ B12, c i ≤
        ∑ i ∈ B12, c i * (|inner ℝ (v i) (v t1)| + |inner ℝ (v i) (v t2)|) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi => by
        have := (hall i hi).le; nlinarith [hc_pos i]
    have hsum_ub : ∑ i ∈ B12, c i * (|inner ℝ (v i) (v t1)| + |inner ℝ (v i) (v t2)|) ≤ 8 * M := by
      have hsp : ∑ i ∈ B12, c i * (|inner ℝ (v i) (v t1)| + |inner ℝ (v i) (v t2)|) =
          (∑ i ∈ B12, c i * |inner ℝ (v i) (v t1)|) + (∑ i ∈ B12, c i * |inner ℝ (v i) (v t2)|) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsp]
      have s1 : ∑ i ∈ B12, c i * |inner ℝ (v i) (v t1)| ≤ ∑ i ∈ B t1, c i * |inner ℝ (v i) (v t1)| :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun i _ _ =>
          mul_nonneg (hc_pos i).le (abs_nonneg _)
      have s2 : ∑ i ∈ B12, c i * |inner ℝ (v i) (v t2)| ≤ ∑ i ∈ B t2, c i * |inner ℝ (v i) (v t2)| :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun i _ _ =>
          mul_nonneg (hc_pos i).le (abs_nonneg _)
      linarith [hB_abs_le t1, hB_abs_le t2]
    dsimp only [M] at hB12_wt hgt hsum_ub; linarith
  obtain ⟨t3, _, h312⟩ := ht3_ex
  have h13 : |inner ℝ (v t3) (v t1)| ≤ 9 * M := by linarith [abs_nonneg (inner ℝ (v t3) (v t2))]
  have h23 : |inner ℝ (v t3) (v t2)| ≤ 9 * M := by linarith [abs_nonneg (inner ℝ (v t3) (v t1))]
  -- Prove `A t1`, `A t2`, `A t3` are pairwise disjoint!
  have hdisj_pair : ∀ (a b : Fin r), |inner ℝ (v a) (v b)| ≤ 9 * M → Disjoint (A a) (A b) := by
    intro a b hab
    refine Finset.disjoint_filter.mpr fun i _ ha hb => ?_
    let sa : ℝ := if 0 ≤ inner ℝ (v i) (v a) then 1 else -1
    let sb : ℝ := if 0 ≤ inner ℝ (v i) (v b) then 1 else -1
    have hsa : sa * inner ℝ (v i) (v a) = |inner ℝ (v i) (v a)| := by
      dsimp only [sa]; split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
    have hsb : sb * inner ℝ (v i) (v b) = |inner ℝ (v i) (v b)| := by
      dsimp only [sb]; split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
    have hsasq : sa * sa = 1 := by dsimp only [sa]; split_ifs <;> norm_num
    have hsbsq : sb * sb = 1 := by dsimp only [sb]; split_ifs <;> norm_num
    let u := sa • v a + sb • v b
    have hnorm_u : ‖u‖ ^ 2 ≤ 2 + 18 * M := by
      rw [← real_inner_self_eq_norm_sq]
      dsimp only [u]
      rw [inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hv_norm a, hv_norm b,
        real_inner_comm (v a) (v b)]
      have hprod : |sa * (sb * inner ℝ (v a) (v b))| = |inner ℝ (v a) (v b)| := by
        rw [abs_mul, abs_mul]; dsimp only [sa, sb]; split_ifs <;> simp
      have hterm : sa * (sb * inner ℝ (v a) (v b)) ≤ 9 * M := by
        calc sa * (sb * inner ℝ (v a) (v b)) ≤ |sa * (sb * inner ℝ (v a) (v b))| := le_abs_self _
          _ = |inner ℝ (v a) (v b)| := hprod
          _ ≤ 9 * M := hab
      have h1' : sa * (sa * 1 ^ 2) = 1 := by nlinarith only [hsasq]
      have h2' : sb * (sb * 1 ^ 2) = 1 := by nlinarith only [hsbsq]
      have hterm2 : sb * (sa * inner ℝ (v a) (v b)) = sa * (sb * inner ℝ (v a) (v b)) := by ring
      linarith only [h1', h2', hterm, hterm2]
    have hcs : (3 : ℝ) / 2 ≤ ‖u‖ := by
      have hge : (3 : ℝ) / 2 ≤ inner ℝ (v i) u := by
        dsimp only [u]; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hsa, hsb]
        linarith
      have hle : inner ℝ (v i) u ≤ ‖v i‖ * ‖u‖ := real_inner_le_norm _ _
      rw [hv_norm i, one_mul] at hle; linarith
    have hsq : ((3 : ℝ) / 2) ^ 2 ≤ ‖u‖ ^ 2 := by nlinarith only [hcs, norm_nonneg u]
    dsimp only [M] at hnorm_u; linarith only [hsq, hnorm_u]
  have hdisj12 : Disjoint (A t1) (A t2) := hdisj_pair t1 t2 (by rw [real_inner_comm]; linarith only [h12, hM_nn])
  have hdisj13 : Disjoint (A t1) (A t3) := hdisj_pair t1 t3 (by rw [real_inner_comm]; exact h13)
  have hdisj23 : Disjoint (A t2) (A t3) := hdisj_pair t2 t3 (by rw [real_inner_comm]; exact h23)
  -- Build invertible continuous linear map `L x = mk3 ⟨v t1, x⟩ ⟨v t2, x⟩ ⟨v t3, x⟩`!
  let Llin : R3 →ₗ[ℝ] R3 :=
    { toFun := fun x => mk3 (inner ℝ (v t1) x) (inner ℝ (v t2) x) (inner ℝ (v t3) x)
      map_add' := fun x y => by ext i; fin_cases i <;> simp [mk3, inner_add_right]
      map_smul' := fun r x => by ext i; fin_cases i <;> simp [mk3, real_inner_smul_right] }
  have hL_inj : Function.Injective Llin := by
    rw [injective_iff_map_eq_zero]
    -- Show `{v t1, v t2, v t3}` is linearly independent, hence spans `ℝ³`, so `⟨v t_k, x⟩ = 0` forces `x = 0`!
    -- Even faster: construct the adjoint map `G(y) = y 0 • v t1 + y 1 • v t2 + y 2 • v t3`,
    -- prove `G` is injective (hence surjective), then `⟨G y, x⟩ = 0` for all `y` forces `x = 0`!
    let G : R3 →ₗ[ℝ] R3 :=
      { toFun := fun y => y 0 • v t1 + y 1 • v t2 + y 2 • v t3
        map_add' := fun a b => by simp only [PiLp.add_apply, add_smul]; abel
        map_smul' := fun r a => by simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul, smul_add, smul_smul] }
    have hG_apply : ∀ y : R3, G y = y 0 • v t1 + y 1 • v t2 + y 2 • v t3 := fun _ => rfl
    have hG_inj : Function.Injective G := by
      rw [injective_iff_map_eq_zero]
      intro y hy
      have hsq : ‖G y‖ ^ 2 = 0 := by rw [hy, norm_zero, sq, mul_zero]
      rw [← real_inner_self_eq_norm_sq] at hsq
      have hexp : inner ℝ (G y) (G y) =
          (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2 +
          2 * (y 0 * y 1 * inner ℝ (v t1) (v t2) +
               y 0 * y 2 * inner ℝ (v t1) (v t3) +
               y 1 * y 2 * inner ℝ (v t2) (v t3)) := by
        rw [hG_apply, inner_add_left, inner_add_left, inner_add_right, inner_add_right,
          inner_add_right, inner_add_right, inner_add_right, inner_add_right]
        simp only [real_inner_smul_left, real_inner_smul_right]
        simp only [real_inner_self_eq_norm_sq, hv_norm t1, hv_norm t2, hv_norm t3, one_pow]
        rw [real_inner_comm (v t1) (v t2), real_inner_comm (v t1) (v t3), real_inner_comm (v t2) (v t3)]
        ring
      have hb12 : |y 0 * y 1 * inner ℝ (v t1) (v t2)| ≤ 9 * M * ((y 0) ^ 2 + (y 1) ^ 2) / 2 := by
        rw [abs_mul, abs_mul, real_inner_comm]
        have h1 : |y 0| * |y 1| ≤ ((y 0) ^ 2 + (y 1) ^ 2) / 2 := by
          have := sq_nonneg (|y 0| - |y 1|); rw [sub_sq, sq_abs, sq_abs] at this; linarith
        have h12' : |inner ℝ (v t2) (v t1)| ≤ 9 * M := by linarith only [h12, hM_nn]
        calc |y 0| * |y 1| * |inner ℝ (v t2) (v t1)|
            ≤ ((y 0) ^ 2 + (y 1) ^ 2) / 2 * (9 * M) :=
              mul_le_mul h1 h12' (abs_nonneg _) (by positivity)
          _ = 9 * M * ((y 0) ^ 2 + (y 1) ^ 2) / 2 := by ring
      have hb13 : |y 0 * y 2 * inner ℝ (v t1) (v t3)| ≤ 9 * M * ((y 0) ^ 2 + (y 2) ^ 2) / 2 := by
        rw [abs_mul, abs_mul, real_inner_comm]
        have h1 : |y 0| * |y 2| ≤ ((y 0) ^ 2 + (y 2) ^ 2) / 2 := by
          have := sq_nonneg (|y 0| - |y 2|); rw [sub_sq, sq_abs, sq_abs] at this; linarith
        calc |y 0| * |y 2| * |inner ℝ (v t3) (v t1)|
            ≤ ((y 0) ^ 2 + (y 2) ^ 2) / 2 * (9 * M) :=
              mul_le_mul h1 h13 (abs_nonneg _) (by positivity)
          _ = 9 * M * ((y 0) ^ 2 + (y 2) ^ 2) / 2 := by ring
      have hb23 : |y 1 * y 2 * inner ℝ (v t2) (v t3)| ≤ 9 * M * ((y 1) ^ 2 + (y 2) ^ 2) / 2 := by
        rw [abs_mul, abs_mul, real_inner_comm]
        have h1 : |y 1| * |y 2| ≤ ((y 1) ^ 2 + (y 2) ^ 2) / 2 := by
          have := sq_nonneg (|y 1| - |y 2|); rw [sub_sq, sq_abs, sq_abs] at this; linarith
        calc |y 1| * |y 2| * |inner ℝ (v t3) (v t2)|
            ≤ ((y 1) ^ 2 + (y 2) ^ 2) / 2 * (9 * M) :=
              mul_le_mul h1 h23 (abs_nonneg _) (by positivity)
          _ = 9 * M * ((y 1) ^ 2 + (y 2) ^ 2) / 2 := by ring
      have hlb : (1 - 18 * M) * ((y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2) ≤ 0 := by
        have l1 := (abs_le.mp hb12).1; have l2 := (abs_le.mp hb13).1; have l3 := (abs_le.mp hb23).1
        dsimp only [M] at l1 l2 l3 ⊢
        linarith only [hsq, hexp, l1, l2, l3]
      have hpos_c : 0 < 1 - 18 * M := by dsimp only [M]; norm_num
      have hsum0 : (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2 = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_right hlb hpos_c) (by positivity)
      ext i; fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, PiLp.zero_apply] <;>
        nlinarith only [hsum0, sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2)]
    intro x hx
    obtain ⟨y, hy⟩ := LinearMap.surjective_of_injective hG_inj x
    have h0' : inner ℝ (v t1) x = 0 := by
      have := congrArg (fun z : R3 => z 0) hx; simpa [Llin, mk3] using this
    have h1' : inner ℝ (v t2) x = 0 := by
      have := congrArg (fun z : R3 => z 1) hx; simpa [Llin, mk3] using this
    have h2' : inner ℝ (v t3) x = 0 := by
      have := congrArg (fun z : R3 => z 2) hx; simpa [Llin, mk3] using this
    have hxx : inner ℝ x x = 0 := by
      calc inner ℝ x x = inner ℝ (G y) x := by rw [hy]
        _ = inner ℝ (y 0 • v t1 + y 1 • v t2 + y 2 • v t3) x := by rw [hG_apply]
        _ = 0 := by
          rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
            real_inner_smul_left, h0', h1', h2']; ring
    exact inner_self_eq_zero.mp hxx
  let A_eq : R3 ≃L[ℝ] R3 :=
    LinearEquiv.toContinuousLinearEquiv
      (LinearEquiv.ofBijective Llin ⟨hL_inj, LinearMap.surjective_of_injective hL_inj⟩)
  -- Outer inclusion: `A_eq '' S' ⊆ unitCube` (directly from `hsupport`!).
  have houter : A_eq '' S' ⊆ unitCube := by
    rintro _ ⟨x, hx, rfl⟩ i
    fin_cases i
    · change |inner ℝ (v t1) x| ≤ 1; exact hsupport t1 x hx
    · change |inner ℝ (v t2) x| ≤ 1; exact hsupport t2 x hx
    · change |inner ℝ (v t3) x| ≤ 1; exact hsupport t3 x hx
  -- Inner inclusion: `(39 / 40) • unitCube ⊆ A_eq '' S'` via 3-step corner interpolation!
  have hinner : (fun z : R3 => ((39 : ℝ) / 40) • z) '' unitCube ⊆ A_eq '' S' := by
    refine convex_contains_box_of_corners (John.isConvexBody_image_linearEquiv hS' A_eq).2.1
      (by norm_num) ?_
    intro s0 s1 s2 hs0 hs1 hs2
    let u : R3 := s0 • v t1 + s1 • v t2 + s2 • v t3
    have hs0sq : s0 * s0 = 1 := by rcases hs0 with rfl | rfl <;> norm_num
    have hs1sq : s1 * s1 = 1 := by rcases hs1 with rfl | rfl <;> norm_num
    have hs2sq : s2 * s2 = 1 := by rcases hs2 with rfl | rfl <;> norm_num
    have hu_norm : ‖u‖ ≤ 2 := by
      have hsq : ‖u‖ ^ 2 ≤ 4 := by
        rw [← real_inner_self_eq_norm_sq]
        dsimp only [u]
        rw [inner_add_left, inner_add_left, inner_add_right, inner_add_right,
          inner_add_right, inner_add_right, inner_add_right, inner_add_right]
        simp only [real_inner_smul_left, real_inner_smul_right]
        simp only [real_inner_self_eq_norm_sq, hv_norm t1, hv_norm t2, hv_norm t3, one_pow]
        rw [real_inner_comm (v t1) (v t2), real_inner_comm (v t1) (v t3), real_inner_comm (v t2) (v t3)]
        have b12 : s0 * (s1 * inner ℝ (v t1) (v t2)) ≤ 9 * M := by
          have : |s0 * (s1 * inner ℝ (v t1) (v t2))| = |inner ℝ (v t2) (v t1)| := by
            rw [abs_mul, abs_mul, real_inner_comm]; rcases hs0 with rfl | rfl <;> rcases hs1 with rfl | rfl <;> simp
          exact (le_abs_self _).trans (this ▸ by linarith only [h12, hM_nn])
        have b13 : s0 * (s2 * inner ℝ (v t1) (v t3)) ≤ 9 * M := by
          have : |s0 * (s2 * inner ℝ (v t1) (v t3))| = |inner ℝ (v t3) (v t1)| := by
            rw [abs_mul, abs_mul, real_inner_comm]; rcases hs0 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> simp
          exact (le_abs_self _).trans (this ▸ h13)
        have b23 : s1 * (s2 * inner ℝ (v t2) (v t3)) ≤ 9 * M := by
          have : |s1 * (s2 * inner ℝ (v t2) (v t3))| = |inner ℝ (v t3) (v t2)| := by
            rw [abs_mul, abs_mul, real_inner_comm]; rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> simp
          exact (le_abs_self _).trans (this ▸ h23)
        have h0s : s0 * (s0 * 1 ^ 2) = 1 := by nlinarith only [hs0sq]
        have h1s : s1 * (s1 * 1 ^ 2) = 1 := by nlinarith only [hs1sq]
        have h2s : s2 * (s2 * 1 ^ 2) = 1 := by nlinarith only [hs2sq]
        have c12 : s1 * (s0 * inner ℝ (v t1) (v t2)) = s0 * (s1 * inner ℝ (v t1) (v t2)) := by ring
        have c13 : s2 * (s0 * inner ℝ (v t1) (v t3)) = s0 * (s2 * inner ℝ (v t1) (v t3)) := by ring
        have c23 : s2 * (s1 * inner ℝ (v t2) (v t3)) = s1 * (s2 * inner ℝ (v t2) (v t3)) := by ring
        dsimp only [M] at b12 b13 b23 ⊢; linarith only [h0s, h1s, h2s, b12, b13, b23, c12, c13, c23]
      nlinarith only [hsq, norm_nonneg u]
    -- Lower bound `F u ≥ 3 - 24 * M` using pairwise disjointness of `A t1, A t2, A t3`!
    have hF_ge : 3 - 24 * M ≤ F u := by
      have hdisj12_3 : Disjoint (A t1 ∪ A t2) (A t3) := Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩
      have hsub_u : ∑ i ∈ (A t1 ∪ A t2) ∪ A t3, c i * |inner ℝ (v i) u| ≤ F u :=
        Finset.sum_le_univ_sum_of_nonneg fun i => mul_nonneg (hc_pos i).le (abs_nonneg _)
      rw [Finset.sum_union hdisj12_3, Finset.sum_union hdisj12] at hsub_u
      -- Helper on each cluster `A t_k`:
      have htri_u : ∀ (i : Fin r),
          |inner ℝ (v i) (v t1)| - |inner ℝ (v i) (v t2)| - |inner ℝ (v i) (v t3)| ≤ |inner ℝ (v i) u| ∧
          |inner ℝ (v i) (v t2)| - |inner ℝ (v i) (v t1)| - |inner ℝ (v i) (v t3)| ≤ |inner ℝ (v i) u| ∧
          |inner ℝ (v i) (v t3)| - |inner ℝ (v i) (v t1)| - |inner ℝ (v i) (v t2)| ≤ |inner ℝ (v i) u| := by
        intro i
        have hu_i : inner ℝ (v i) u =
            s0 * inner ℝ (v i) (v t1) + s1 * inner ℝ (v i) (v t2) + s2 * inner ℝ (v i) (v t3) := by
          dsimp only [u]; rw [inner_add_right, inner_add_right, real_inner_smul_right,
            real_inner_smul_right, real_inner_smul_right]
        have ha0 : |s0 * inner ℝ (v i) (v t1)| = |inner ℝ (v i) (v t1)| := by
          rw [abs_mul]; rcases hs0 with rfl | rfl <;> simp
        have ha1 : |s1 * inner ℝ (v i) (v t2)| = |inner ℝ (v i) (v t2)| := by
          rw [abs_mul]; rcases hs1 with rfl | rfl <;> simp
        have ha2 : |s2 * inner ℝ (v i) (v t3)| = |inner ℝ (v i) (v t3)| := by
          rw [abs_mul]; rcases hs2 with rfl | rfl <;> simp
        rw [hu_i]
        refine ⟨?_, ?_, ?_⟩
        · have h1 := abs_add_le (s0 * inner ℝ (v i) (v t1) + s1 * inner ℝ (v i) (v t2) + s2 * inner ℝ (v i) (v t3))
            (-(s1 * inner ℝ (v i) (v t2) + s2 * inner ℝ (v i) (v t3)))
          have h2 : s0 * inner ℝ (v i) (v t1) + s1 * inner ℝ (v i) (v t2) + s2 * inner ℝ (v i) (v t3) +
              -(s1 * inner ℝ (v i) (v t2) + s2 * inner ℝ (v i) (v t3)) = s0 * inner ℝ (v i) (v t1) := by ring
          rw [h2, ha0, abs_neg] at h1
          have h3 := abs_add_le (s1 * inner ℝ (v i) (v t2)) (s2 * inner ℝ (v i) (v t3))
          rw [ha1, ha2] at h3; linarith
        · have h1 := abs_add_le (s0 * inner ℝ (v i) (v t1) + s1 * inner ℝ (v i) (v t2) + s2 * inner ℝ (v i) (v t3))
            (-(s0 * inner ℝ (v i) (v t1) + s2 * inner ℝ (v i) (v t3)))
          have h2 : s0 * inner ℝ (v i) (v t1) + s1 * inner ℝ (v i) (v t2) + s2 * inner ℝ (v i) (v t3) +
              -(s0 * inner ℝ (v i) (v t1) + s2 * inner ℝ (v i) (v t3)) = s1 * inner ℝ (v i) (v t2) := by ring
          rw [h2, ha1, abs_neg] at h1
          have h3 := abs_add_le (s0 * inner ℝ (v i) (v t1)) (s2 * inner ℝ (v i) (v t3))
          rw [ha0, ha2] at h3; linarith
        · have h1 := abs_add_le (s0 * inner ℝ (v i) (v t1) + s1 * inner ℝ (v i) (v t2) + s2 * inner ℝ (v i) (v t3))
            (-(s0 * inner ℝ (v i) (v t1) + s1 * inner ℝ (v i) (v t2)))
          have h2 : s0 * inner ℝ (v i) (v t1) + s1 * inner ℝ (v i) (v t2) + s2 * inner ℝ (v i) (v t3) +
              -(s0 * inner ℝ (v i) (v t1) + s1 * inner ℝ (v i) (v t2)) = s2 * inner ℝ (v i) (v t3) := by ring
          rw [h2, ha2, abs_neg] at h1
          have h3 := abs_add_le (s0 * inner ℝ (v i) (v t1)) (s1 * inner ℝ (v i) (v t2))
          rw [ha0, ha1] at h3; linarith
      have hA_abs_ge : ∀ t : Fin r, 1 - 4 * M ≤ ∑ i ∈ A t, c i * |inner ℝ (v i) (v t)| := fun t => by
        refine (hA_sq_ge t).trans (Finset.sum_le_sum fun i _ => ?_)
        have hle1 : |inner ℝ (v i) (v t)| ≤ 1 := by
          calc |inner ℝ (v i) (v t)| ≤ ‖v i‖ * ‖v t‖ := abs_real_inner_le_norm _ _
            _ = 1 := by rw [hv_norm i, hv_norm t, mul_one]
        have hsq : |inner ℝ (v i) (v t)| ^ 2 ≤ |inner ℝ (v i) (v t)| := by nlinarith [abs_nonneg (inner ℝ (v i) (v t))]
        exact mul_le_mul_of_nonneg_left hsq (hc_pos i).le
      have hsub_B : ∀ a b : Fin r, Disjoint (A a) (A b) → A a ⊆ B b := fun a b hd i hi => by
        have hnot : i ∉ A b := Finset.disjoint_left.mp hd hi
        simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot ⊢
        exact hnot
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
      -- Cross-sum bounds: `(A t2 ∪ A t3) ⊆ B t1`, etc.!
      have hcr1 : (∑ i ∈ A t2, c i * |inner ℝ (v i) (v t1)|) + (∑ i ∈ A t3, c i * |inner ℝ (v i) (v t1)|) ≤ 4 * M := by
        rw [← Finset.sum_union hdisj23]
        exact (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.union_subset (hsub_B t2 t1 hdisj12.symm) (hsub_B t3 t1 hdisj13.symm))
          fun i _ _ => mul_nonneg (hc_pos i).le (abs_nonneg _)).trans (hB_abs_le t1)
      have hcr2 : (∑ i ∈ A t1, c i * |inner ℝ (v i) (v t2)|) + (∑ i ∈ A t3, c i * |inner ℝ (v i) (v t2)|) ≤ 4 * M := by
        rw [← Finset.sum_union hdisj13]
        exact (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.union_subset (hsub_B t1 t2 hdisj12) (hsub_B t3 t2 hdisj23.symm))
          fun i _ _ => mul_nonneg (hc_pos i).le (abs_nonneg _)).trans (hB_abs_le t2)
      have hcr3 : (∑ i ∈ A t1, c i * |inner ℝ (v i) (v t3)|) + (∑ i ∈ A t2, c i * |inner ℝ (v i) (v t3)|) ≤ 4 * M := by
        rw [← Finset.sum_union hdisj12]
        exact (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.union_subset (hsub_B t1 t3 hdisj13) (hsub_B t2 t3 hdisj23))
          fun i _ _ => mul_nonneg (hc_pos i).le (abs_nonneg _)).trans (hB_abs_le t3)
      linarith [hA_abs_ge t1, hA_abs_ge t2, hA_abs_ge t3]
    -- Pick `x ∈ S'` maximizing `⟨x, u⟩` (so `⟨x, u⟩ = supportFn S' u ≥ F u - 2 M ≥ 3 - 26 M = 3 - 1/40`)!
    obtain ⟨x, hxS, hxmax⟩ := hS'.1.exists_isMaxOn hS'_ne
      (continuous_id.inner (𝕜 := ℝ) continuous_const).continuousOn
    have hxu_eq : inner ℝ x u = supportFn S' u := by
      apply le_antisymm
      · exact inner_le_supportFn hS'.1 hxS u
      · rw [supportFn_le_iff hS'.1 hS'_ne]; exact fun z hz => hxmax hz
    have hxu_ge : 3 - 26 * M ≤ inner ℝ x u := by
      have hg := hgap_R3 u
      have h2M : M * ‖u‖ ≤ 2 * M := by dsimp only [M]; linarith
      linarith
    have hsum_eq : inner ℝ x u =
        s0 * inner ℝ (v t1) x + s1 * inner ℝ (v t2) x + s2 * inner ℝ (v t3) x := by
      rw [real_inner_comm]
      dsimp only [u]; rw [inner_add_left, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left]
    have hb0 : s0 * inner ℝ (v t1) x ≤ 1 := by
      have := abs_le.mp (hsupport t1 x hxS); rcases hs0 with rfl | rfl <;> linarith
    have hb1 : s1 * inner ℝ (v t2) x ≤ 1 := by
      have := abs_le.mp (hsupport t2 x hxS); rcases hs1 with rfl | rfl <;> linarith
    have hb2 : s2 * inner ℝ (v t3) x ≤ 1 := by
      have := abs_le.mp (hsupport t3 x hxS); rcases hs2 with rfl | rfl <;> linarith
    refine ⟨A_eq x, mem_image_of_mem A_eq hxS, ?_, ?_, ?_⟩
    · change s0 * inner ℝ (v t1) x ≥ (39 : ℝ) / 40; dsimp only [M] at hxu_ge; linarith
    · change s1 * inner ℝ (v t2) x ≥ (39 : ℝ) / 40; dsimp only [M] at hxu_ge; linarith
    · change s2 * inner ℝ (v t3) x ≥ (39 : ℝ) / 40; dsimp only [M] at hxu_ge; linarith
  exact ⟨A_eq, hinner, houter⟩

/-- **Theorem III (High Mean-Width Asymmetric Hadwiger Illumination Form)**:
Every non-parallelepiped compact convex body `K ⊂ ℝ³` whose halved difference body `S = (1/2)(K - K)`
is in John's position (`B³ ⊆ S` with isotropic contact decomposition) and satisfies
`∫ u : S2, supportFn S u.1 ∂σSphere > 3 / 2 - 1 / 10^12` is illuminated by 7 nonzero directions. -/
theorem hadwiger_3d_high_mean_width_illumination {K : Set R3} (hK : IsConvexBody K)
    (h_not_para : ¬ IsParallelepiped K)
    (hB : Metric.closedBall (0 : R3) 1 ⊆ halvedDiff K)
    {r : ℕ} {v : Fin r → R3} {c : Fin r → ℝ}
    (hr : 3 ≤ r)
    (hv_norm : ∀ s : Fin r, ‖v s‖ = 1)
    (hc_pos : ∀ s : Fin r, 0 < c s)
    (hc_sum : ∑ s : Fin r, c s = 3)
    (hdecomp : ∀ x y : R3, inner ℝ x y = ∑ s : Fin r, c s * inner ℝ (v s) x * inner ℝ (v s) y)
    (hsupport : ∀ s : Fin r, ∀ x ∈ halvedDiff K, |inner ℝ (v s) x| ≤ 1)
    (hmean_gt : (3 : ℝ) / 2 - (1 : ℝ) / (10 : ℝ) ^ 12 <
      ∫ u : S2, supportFn (halvedDiff K) u.1 ∂σSphere) :
    ∃ (d : Fin 7 → R3), (∀ i, d i ≠ 0) ∧
      ∀ x ∈ frontier K, ∃ i : Fin 7, Illuminates K (d i) x := by
  have hS : IsConvexBody (halvedDiff K) := John.halvedDiff_isConvexBody hK
  obtain ⟨A, hS_in, hS_out⟩ :=
    john_near_cube_of_high_mean_width hS hB hr hv_norm hc_pos hc_sum hdecomp hsupport hmean_gt
  exact near_cube_diff_body_illumination hK h_not_para A hS_in hS_out

/-- **Theorem III (High Mean-Width Asymmetric Hadwiger Covering Form `c(K) ≤ 7`)**. -/
theorem hadwiger_3d_high_mean_width_c7 {K : Set R3} (hK : IsConvexBody K)
    (h_not_para : ¬ IsParallelepiped K)
    (hB : Metric.closedBall (0 : R3) 1 ⊆ halvedDiff K)
    {r : ℕ} {v : Fin r → R3} {c : Fin r → ℝ}
    (hr : 3 ≤ r)
    (hv_norm : ∀ s : Fin r, ‖v s‖ = 1)
    (hc_pos : ∀ s : Fin r, 0 < c s)
    (hc_sum : ∑ s : Fin r, c s = 3)
    (hdecomp : ∀ x y : R3, inner ℝ x y = ∑ s : Fin r, c s * inner ℝ (v s) x * inner ℝ (v s) y)
    (hsupport : ∀ s : Fin r, ∀ x ∈ halvedDiff K, |inner ℝ (v s) x| ≤ 1)
    (hmean_gt : (3 : ℝ) / 2 - (1 : ℝ) / (10 : ℝ) ^ 12 <
      ∫ u : S2, supportFn (halvedDiff K) u.1 ∂σSphere) :
    ∃ (ρ : ℝ), 0 < ρ ∧ ρ < 1 ∧ ∃ (w : Fin 7 → R3),
      K ⊆ ⋃ i : Fin 7, (fun x => ρ • x + w i) '' K := by
  have hS : IsConvexBody (halvedDiff K) := John.halvedDiff_isConvexBody hK
  obtain ⟨A, hS_in, hS_out⟩ :=
    john_near_cube_of_high_mean_width hS hB hr hv_norm hc_pos hc_sum hdecomp hsupport hmean_gt
  exact near_cube_diff_body_c7 hK h_not_para A hS_in hS_out

end

end NearCube
end Hadwiger3D
