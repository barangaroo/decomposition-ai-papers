import Mathlib
import Solution.Interfaces
import Solution.Spherical
import Solution.John.Parallelepiped
import Solution.John.Decomposition

open Set Metric Finset MeasureTheory
open scoped Topology

namespace Hadwiger3D

open John

noncomputable section

/-! ### Theorem 5.3: Mean width in John's position -/

private lemma supportFn_zero {C : Set R3} (hCne : C.Nonempty) :
    supportFn C 0 = 0 := by
  unfold supportFn
  have hImg : (fun x : R3 => inner ℝ x (0 : R3)) '' C = {0} := by
    ext r
    simp only [mem_image, inner_zero_right, mem_singleton_iff]
    constructor
    · rintro ⟨_, _, rfl⟩; rfl
    · rintro rfl; rcases hCne with ⟨x, hx⟩; exact ⟨x, hx, rfl⟩
  rw [hImg, csSup_singleton]

/-- Upper bound and rigidity for the mean width of a convex body `S'` in John's position:
`∫ u : S², supportFn S' u ∂σSphere ≤ 3 / 2`, and equality forces `IsParallelepiped S'`. -/
theorem meanWidth_john_le_and_rigidity {S' : Set R3}
    (hS' : IsConvexBody S')
    (hB : Metric.closedBall (0 : R3) 1 ⊆ S')
    {r : ℕ} {v : Fin r → R3} {c : Fin r → ℝ}
    (hr : 3 ≤ r)
    (hv_norm : ∀ s : Fin r, ‖v s‖ = 1)
    (hv_noncol : ∀ s t : Fin r, s ≠ t → v s ≠ v t ∧ v s ≠ -(v t))
    (hc_pos : ∀ s : Fin r, 0 < c s)
    (hc_sum : ∑ s : Fin r, c s = 3)
    (hdecomp : ∀ x y : R3, inner ℝ x y = ∑ s : Fin r, c s * inner ℝ (v s) x * inner ℝ (v s) y)
    (hsupport : ∀ s : Fin r, ∀ x ∈ S', |inner ℝ (v s) x| ≤ 1)
    (h_half : ∀ w : R3, ‖w‖ = 1 → ∫ u : S2, |inner ℝ w u.1| ∂σSphere = 1 / 2) :
    Continuous (fun u : S2 => supportFn S' u.1) ∧
    (∫ u : S2, supportFn S' u.1 ∂σSphere ≤ 3 / 2) ∧
    (∫ u : S2, supportFn S' u.1 ∂σSphere = 3 / 2 → IsParallelepiped S') := by
  have : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : R3) 1)
  have hS'_ne : S'.Nonempty := ⟨0, hB (Metric.mem_closedBall_self zero_le_one)⟩
  have hcont_h : Continuous (fun u : S2 => supportFn S' u.1) :=
    (supportFn_continuous hS'.1 hS'_ne).comp continuous_subtype_val
  let F : R3 → ℝ := fun u => ∑ s : Fin r, c s * |inner ℝ (v s) u|
  have hcont_F : Continuous (fun u : S2 => F u.1) :=
    continuous_finsetSum _ fun s _ =>
      continuous_const.mul
        (continuous_abs.comp (continuous_const.inner (𝕜 := ℝ) continuous_subtype_val))
  have hpt : ∀ u : R3, supportFn S' u ≤ F u := by
    intro u
    rw [supportFn_le_iff hS'.1 hS'_ne]
    intro x hx
    rw [hdecomp x u]
    refine Finset.sum_le_sum fun s _ => ?_
    have hcs := le_abs_self (inner ℝ (v s) x * inner ℝ (v s) u)
    rw [abs_mul] at hcs
    have hx_le : |inner ℝ (v s) x| ≤ 1 := hsupport s x hx
    have hc_le : 0 ≤ c s := le_of_lt (hc_pos s)
    calc c s * inner ℝ (v s) x * inner ℝ (v s) u
        = c s * (inner ℝ (v s) x * inner ℝ (v s) u) := by ring
      _ ≤ c s * (|inner ℝ (v s) x| * |inner ℝ (v s) u|) :=
          mul_le_mul_of_nonneg_left hcs hc_le
      _ ≤ c s * (1 * |inner ℝ (v s) u|) := by
          gcongr
      _ = c s * |inner ℝ (v s) u| := by ring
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
    have hterm : ∀ s : Fin r, ∫ u : S2, c s * |inner ℝ (v s) u.1| ∂σSphere = c s * (1 / 2) := by
      intro s
      rw [integral_const_mul, h_half (v s) (hv_norm s)]
    simp_rw [hterm, ← Finset.sum_mul, hc_sum]
    norm_num
  have hle : ∫ u : S2, supportFn S' u.1 ∂σSphere ≤ 3 / 2 := by
    calc ∫ u : S2, supportFn S' u.1 ∂σSphere
        ≤ ∫ u : S2, F u.1 ∂σSphere := integral_mono hint_h hint_F fun u => hpt u.1
      _ = 3 / 2 := hInt_F
  refine ⟨hcont_h, hle, fun heq_int => ?_⟩
  -- Equality case: `F u = supportFn S' u` everywhere on `S²`, hence on all of `ℝ³`.
  let g : S2 → ℝ := fun u => F u.1 - supportFn S' u.1
  have hg_cont : Continuous g := hcont_F.sub hcont_h
  have hg_nonneg : 0 ≤ g := fun u => sub_nonneg.mpr (hpt u.1)
  have hg_int : Integrable g σSphere := hint_F.sub hint_h
  have hg_int_zero : ∫ u : S2, g u ∂σSphere = 0 := by
    dsimp only [g]
    rw [integral_sub hint_F hint_h, hInt_F, heq_int, sub_self]
  have hg_ae : g =ᵐ[σSphere] 0 :=
    (integral_eq_zero_iff_of_nonneg hg_nonneg hg_int).mp hg_int_zero
  have hg_zero : g = 0 :=
    (Continuous.ae_eq_iff_eq σSphere hg_cont continuous_const).mp hg_ae
  have hEq_S2 : ∀ u : S2, supportFn S' u.1 = F u.1 := fun u => by
    have h0 : g u = 0 := congr_fun hg_zero u
    dsimp only [g] at h0
    linarith
  have hEq_R3 : ∀ u : R3, supportFn S' u = F u := by
    intro u
    by_cases hu : u = 0
    · subst hu
      rw [supportFn_zero hS'_ne]
      simp [F]
    · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      let u0 : S2 := ⟨‖u‖⁻¹ • u, by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']⟩
      have hu_eq : u = ‖u‖ • u0.1 := by
        simp [u0, smul_smul, mul_inv_cancel₀ hpos.ne']
      rw [hu_eq, supportFn_smul_nonneg hS'.1 hS'_ne (le_of_lt hpos), hEq_S2 u0]
      dsimp only [F]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      conv_rhs => rw [inner_smul_right, abs_mul, abs_of_pos hpos]
      ring
  -- Step 2: Orthonormality of `v`, hence `r = 3` and `c s = 1`.
  have hv_ortho : Orthonormal ℝ v := by
    refine ⟨hv_norm, fun {t s} hts => ?_⟩
    have hvt_supp : supportFn S' (v t) = 1 := by
      apply le_antisymm
      · rw [supportFn_le_iff hS'.1 hS'_ne]
        intro x hx
        rw [real_inner_comm]
        exact (le_abs_self _).trans (hsupport t x hx)
      · have hvt_mem : v t ∈ S' :=
          hB (by rw [Metric.mem_closedBall, dist_zero_right, hv_norm t])
        calc (1 : ℝ) = inner ℝ (v t) (v t) := by
                rw [real_inner_self_eq_norm_sq, hv_norm t, one_pow]
          _ ≤ supportFn S' (v t) := inner_le_supportFn hS'.1 hvt_mem (v t)
    have hF_vt : F (v t) = 1 := by rw [← hEq_R3 (v t), hvt_supp]
    have hsq_vt : ∑ i : Fin r, c i * |inner ℝ (v i) (v t)| ^ 2 = 1 := by
      have h1 := hdecomp (v t) (v t)
      rw [real_inner_self_eq_norm_sq, hv_norm t, one_pow] at h1
      calc ∑ i : Fin r, c i * |inner ℝ (v i) (v t)| ^ 2
          = ∑ i : Fin r, c i * inner ℝ (v i) (v t) * inner ℝ (v i) (v t) := by
              refine Finset.sum_congr rfl fun i _ => by rw [sq_abs]; ring
        _ = 1 := h1.symm
    have hsum_zero : ∑ i : Fin r, c i * |inner ℝ (v i) (v t)| * (1 - |inner ℝ (v i) (v t)|) = 0 := by
      have hsub : ∑ i : Fin r, c i * |inner ℝ (v i) (v t)| * (1 - |inner ℝ (v i) (v t)|) =
          F (v t) - ∑ i : Fin r, c i * |inner ℝ (v i) (v t)| ^ 2 := by
        dsimp only [F]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsub, hF_vt, hsq_vt, sub_self]
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin r)),
        0 ≤ c i * |inner ℝ (v i) (v t)| * (1 - |inner ℝ (v i) (v t)|) := by
      intro i _
      have habs_le : |inner ℝ (v i) (v t)| ≤ 1 := by
        calc |inner ℝ (v i) (v t)| ≤ ‖v i‖ * ‖v t‖ := abs_real_inner_le_norm (v i) (v t)
          _ = 1 := by rw [hv_norm i, hv_norm t, mul_one]
      have h1 : 0 ≤ 1 - |inner ℝ (v i) (v t)| := sub_nonneg.mpr habs_le
      exact mul_nonneg (mul_nonneg (le_of_lt (hc_pos i)) (abs_nonneg _)) h1
    have hterm_s : c s * |inner ℝ (v s) (v t)| * (1 - |inner ℝ (v s) (v t)|) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero s (Finset.mem_univ s)
    have hcs_ne : c s ≠ 0 := (hc_pos s).ne'
    have hne1 : 1 - |inner ℝ (v s) (v t)| ≠ 0 := by
      intro h0
      have habs1 : |inner ℝ (v s) (v t)| = 1 := by linarith
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs1 with hpos1 | hneg1
      · have hsq : ‖v s - v t‖ ^ 2 = 0 := by
          rw [norm_sub_sq_real, hv_norm s, hv_norm t, hpos1]; ring
        have heq : v s = v t := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
        exact (hv_noncol s t hts.symm).1 heq
      · have hsq : ‖v s + v t‖ ^ 2 = 0 := by
          rw [norm_add_sq_real, hv_norm s, hv_norm t, hneg1]; ring
        have heq : v s = -(v t) := eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
        exact (hv_noncol s t hts.symm).2 heq
    have habs0 : |inner ℝ (v s) (v t)| = 0 := by
      rcases mul_eq_zero.mp hterm_s with h1 | h2
      · rcases mul_eq_zero.mp h1 with h1a | h1b
        · exact absurd h1a hcs_ne
        · exact h1b
      · exact absurd h2 hne1
    dsimp only
    rw [real_inner_comm]
    exact abs_eq_zero.mp habs0
  have hr_le : r ≤ 3 := by
    have hli := hv_ortho.linearIndependent
    have hcard := hli.fintype_card_le_finrank
    rwa [Fintype.card_fin, finrank_euclideanSpace_fin] at hcard
  have hr_eq : r = 3 := le_antisymm hr_le hr
  have hc_one : ∀ t : Fin r, c t = 1 := by
    intro t
    have h1 := hdecomp (v t) (v t)
    rw [real_inner_self_eq_norm_sq, hv_norm t, one_pow] at h1
    rw [Finset.sum_eq_single t] at h1
    · rw [real_inner_self_eq_norm_sq, hv_norm t, one_pow, mul_one, mul_one] at h1
      exact h1.symm
    · intro s _ hst
      simp [hv_ortho.2 hst]
    · intro ht; exact absurd (Finset.mem_univ t) ht
  -- Step 3: Build `Q : R3 ≃L[ℝ] R3` mapping `unitCube` to `S'`.
  let e : Fin 3 ≃ Fin r := finCongr hr_eq.symm
  let w : Fin 3 → R3 := fun i => v (e i)
  have hw_ortho : Orthonormal ℝ w := hv_ortho.comp e e.injective
  have hdecomp_w : ∀ x y : R3, inner ℝ x y = ∑ i : Fin 3, inner ℝ (w i) x * inner ℝ (w i) y := by
    intro x y
    rw [hdecomp x y, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [w, hc_one (e i)]
  let Qlin : R3 ≃ₗ[ℝ] R3 :=
    { toFun := fun x => ∑ i : Fin 3, x i • w i
      map_add' := fun x y => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by simp [add_smul]
      map_smul' := fun a x => by
        simp only [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => by simp [smul_smul]
      invFun := fun y => WithLp.toLp 2 (fun i : Fin 3 => inner ℝ (w i) y)
      left_inv := fun x => by
        ext j
        change inner ℝ (w j) (∑ i : Fin 3, x i • w i) = x j
        rw [inner_sum]
        rw [Finset.sum_eq_single j]
        · rw [inner_smul_right, real_inner_self_eq_norm_sq, hw_ortho.1 j, one_pow, mul_one]
        · intro i _ hij
          rw [inner_smul_right, hw_ortho.2 hij.symm, mul_zero]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      right_inv := fun y => by
        have hinner : ∀ z : R3, inner ℝ (∑ i : Fin 3, inner ℝ (w i) y • w i) z = inner ℝ y z := by
          intro z
          rw [sum_inner, hdecomp_w y z]
          refine Finset.sum_congr rfl fun i _ => by
            rw [inner_smul_left, RCLike.conj_to_real]
        have hzero : inner ℝ ((∑ i : Fin 3, inner ℝ (w i) y • w i) - y)
            ((∑ i : Fin 3, inner ℝ (w i) y • w i) - y) = 0 := by
          rw [inner_sub_left, hinner, sub_self]
        exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero) }
  let Q : R3 ≃L[ℝ] R3 := Qlin.toContinuousLinearEquiv
  have hQ_apply : ∀ x : R3, Q x = ∑ i : Fin 3, x i • w i := fun _ => rfl
  have hQ_supp : ∀ u : R3, supportFn (Q '' unitCube) u = ∑ i : Fin 3, |inner ℝ (w i) u| := by
    intro u
    have hcompQ : IsCompact (Q '' unitCube) := isCompact_unitCube.image Q.continuous
    have hneQ : (Q '' unitCube).Nonempty := ⟨Q 0, ⟨0, fun i => by simp, rfl⟩⟩
    apply le_antisymm
    · rw [supportFn_le_iff hcompQ hneQ]
      rintro _ ⟨x, hx, rfl⟩
      rw [hQ_apply, sum_inner]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [inner_smul_left, RCLike.conj_to_real]
      calc x i * inner ℝ (w i) u
          ≤ |x i * inner ℝ (w i) u| := le_abs_self _
        _ = |x i| * |inner ℝ (w i) u| := abs_mul _ _
        _ ≤ 1 * |inner ℝ (w i) u| := by gcongr; exact hx i
        _ = |inner ℝ (w i) u| := one_mul _
    · let x₀ : R3 := WithLp.toLp 2 (fun i : Fin 3 => if 0 ≤ inner ℝ (w i) u then (1 : ℝ) else -1)
      have hx₀ : x₀ ∈ unitCube := fun i => by
        change |if 0 ≤ inner ℝ (w i) u then (1 : ℝ) else -1| ≤ 1
        split_ifs <;> norm_num
      have hval : inner ℝ (Q x₀) u = ∑ i : Fin 3, |inner ℝ (w i) u| := by
        rw [hQ_apply, sum_inner]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inner_smul_left, RCLike.conj_to_real]
        change (if 0 ≤ inner ℝ (w i) u then (1 : ℝ) else -1) * inner ℝ (w i) u = |inner ℝ (w i) u|
        split_ifs with hge
        · rw [one_mul, abs_of_nonneg hge]
        · push Not at hge
          rw [neg_one_mul, abs_of_neg hge]
      rw [← hval]
      exact inner_le_supportFn hcompQ ⟨x₀, hx₀, rfl⟩ u
  have hSupp_eq : ∀ u : R3, supportFn S' u = supportFn (Q '' unitCube) u := by
    intro u
    rw [hEq_R3 u, hQ_supp u]
    dsimp only [F]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i _ => by simp [w, hc_one (e i)]
  have hS'_eq : S' = Q '' unitCube := by
    have hcompQ : IsCompact (Q '' unitCube) := isCompact_unitCube.image Q.continuous
    have hconvQ : Convex ℝ (Q '' unitCube) := convex_unitCube.linear_image Q.toLinearMap
    have hneQ : (Q '' unitCube).Nonempty := ⟨Q 0, ⟨0, fun i => by simp, rfl⟩⟩
    exact eq_of_supportFn_eq hS'.1 hS'.2.1 hS'_ne hcompQ hconvQ hneQ hSupp_eq
  refine ⟨Q, 0, ?_⟩
  simpa using hS'_eq

/-- **Theorem 5.3 (Conditional on `integral_abs_inner_σSphere`)**:
If `K ⊂ ℝ³` is a convex body that is not a parallelepiped, then there exist `M : R3 ≃L[ℝ] R3`
and `p₀ ∈ interior K` such that `K̃ := M.symm '' ((fun x => x - p₀) '' K)` and
`S̃ := M.symm '' halvedDiff K = halvedDiff K̃` satisfy `0 ∈ interior K̃`, `B³ ⊆ S̃`,
`Continuous (fun u : S2 => supportFn S̃ u.1)`, and `∫ u : S2, supportFn S̃ u.1 ∂σSphere < 3 / 2`. -/
theorem meanWidth_john_strict_lt_of_integral_abs_inner {K : Set R3}
    (hK : IsConvexBody K)
    (hNotP : ¬ IsParallelepiped K)
    (h_half : ∀ w : R3, ‖w‖ = 1 → ∫ u : S2, |inner ℝ w u.1| ∂σSphere = 1 / 2) :
    ∃ (M : R3 ≃L[ℝ] R3) (p₀ : R3),
      let K' := M.symm '' ((fun x => x - p₀) '' K)
      let S' := M.symm '' halvedDiff K
      IsConvexBody K' ∧
      (0 : R3) ∈ interior K' ∧
      halvedDiff K' = S' ∧
      Metric.closedBall (0 : R3) 1 ⊆ S' ∧
      Continuous (fun u : S2 => supportFn S' u.1) ∧
      ∫ u : S2, supportFn S' u.1 ∂σSphere < 3 / 2 := by
  have hS : IsConvexBody (halvedDiff K) := halvedDiff_isConvexBody hK
  have hS_symm : ∀ x : R3, x ∈ halvedDiff K ↔ -x ∈ halvedDiff K := halvedDiff_symm K
  have hS_zero : (0 : R3) ∈ interior (halvedDiff K) := zero_mem_interior_halvedDiff hK
  obtain ⟨M, hB, hS', hS'_symm, hS'_zero, r, v, c, hr, hv_spec, hv_noncol, hc_pos, hc_sum,
      hdecomp, hsupport⟩ := john_decomposition_symm hS hS_symm hS_zero
  rcases hK.2.2 with ⟨p₀, hp₀⟩
  let K0 : Set R3 := (fun x => x - p₀) '' K
  let K' : Set R3 := M.symm '' K0
  have hK0 : IsConvexBody K0 := by
    have h := isConvexBody_image_affine hK (ContinuousLinearEquiv.refl ℝ R3) (-p₀)
    simpa [K0, sub_eq_add_neg] using h
  have hK' : IsConvexBody K' := isConvexBody_image_linearEquiv hK0 M.symm
  have h0_K0 : (0 : R3) ∈ interior K0 := by
    let e : R3 ≃ₜ R3 := Homeomorph.addRight (-p₀)
    have hEq : K0 = e '' K := by
      ext x; simp [K0, e, sub_eq_add_neg]
    rw [hEq, ← e.image_interior]
    exact ⟨p₀, hp₀, by simp [e]⟩
  have h0_K' : (0 : R3) ∈ interior K' := by
    change (0 : R3) ∈ interior (M.symm.toHomeomorph '' K0)
    rw [← M.symm.toHomeomorph.image_interior]
    exact ⟨0, h0_K0, map_zero M.symm⟩
  have hhd_K' : halvedDiff K' = M.symm '' halvedDiff K := by
    dsimp only [K', K0]
    rw [halvedDiff_image_linearEquiv, halvedDiff_translate]
  obtain ⟨hcont, hle, hrig⟩ :=
    meanWidth_john_le_and_rigidity hS' hB hr (fun s => (hv_spec s).1) hv_noncol
      hc_pos hc_sum hdecomp hsupport h_half
  have hne : ∫ u : S2, supportFn (M.symm '' halvedDiff K) u.1 ∂σSphere ≠ 3 / 2 := by
    intro heq
    have hP_S' : IsParallelepiped (M.symm '' halvedDiff K) := hrig heq
    have hP_S : IsParallelepiped (halvedDiff K) :=
      (isParallelepiped_image_linearEquiv_iff (halvedDiff K) M.symm).mp hP_S'
    exact hNotP ((halvedDiff_isParallelepiped_iff hK).mp hP_S)
  exact ⟨M, p₀, hK', h0_K', hhd_K', hB, hcont, lt_of_le_of_ne hle hne⟩

/-- **Theorem 5.3 (Mean width in John's position, strict inequality for non-parallelepipeds)**:
If `K ⊂ ℝ³` is a convex body that is not a parallelepiped, then there exist `M : R3 ≃L[ℝ] R3`
and `p₀ : R3` such that `K̃ := M.symm '' ((fun x => x - p₀) '' K)` and
`S̃ := M.symm '' halvedDiff K = halvedDiff K̃` satisfy `IsConvexBody K̃`, `0 ∈ interior K̃`,
`B³ ⊆ S̃`, `Continuous (fun u : S2 => supportFn S̃ u.1)`, and
`∫ u : S2, supportFn S̃ u.1 ∂σSphere < 3 / 2`. -/
theorem meanWidth_john_strict_lt {K : Set R3}
    (hK : IsConvexBody K)
    (hNotP : ¬ IsParallelepiped K) :
    ∃ (M : R3 ≃L[ℝ] R3) (p₀ : R3),
      let K' := M.symm '' ((fun x => x - p₀) '' K)
      let S' := M.symm '' halvedDiff K
      IsConvexBody K' ∧
      (0 : R3) ∈ interior K' ∧
      halvedDiff K' = S' ∧
      Metric.closedBall (0 : R3) 1 ⊆ S' ∧
      Continuous (fun u : S2 => supportFn S' u.1) ∧
      ∫ u : S2, supportFn S' u.1 ∂σSphere < 3 / 2 :=
  meanWidth_john_strict_lt_of_integral_abs_inner hK hNotP
    (fun _ hw => integral_abs_inner_σSphere hw)

/-- Convenience identity rewriting the John normalization `M.symm '' ((fun x => x - p₀) '' K)`
as a single invertible affine map `(fun x => M.symm x + (-M.symm p₀)) '' K`. -/
theorem john_normalize_eq_affine (K : Set R3) (M : R3 ≃L[ℝ] R3) (p₀ : R3) :
    M.symm '' ((fun x => x - p₀) '' K) = (fun x => M.symm x + (-M.symm p₀)) '' K := by
  ext y
  simp only [mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, by rw [map_sub, sub_eq_add_neg]⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x - p₀, ⟨x, hx, rfl⟩, by rw [map_sub, sub_eq_add_neg]⟩

end

end Hadwiger3D
