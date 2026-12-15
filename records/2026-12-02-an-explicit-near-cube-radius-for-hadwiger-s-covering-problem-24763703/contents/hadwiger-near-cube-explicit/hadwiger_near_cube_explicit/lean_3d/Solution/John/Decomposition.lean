import Mathlib
import Solution.Interfaces
import Solution.John.Parallelepiped
import Solution.John.Mat3

open Set Metric Finset Filter
open scoped Topology

namespace Hadwiger3D

open John

noncomputable section

/-! ### Theorem 5.2: John's decomposition for centrally symmetric convex bodies -/

/-- Supporting normal at a unit-sphere contact point of a convex body containing the unit ball
must coincide with the contact point itself. -/
private lemma contact_abs_inner_le_one {S' : Set R3}
    (hS' : IsConvexBody S')
    (hS'_symm : ∀ x : R3, x ∈ S' ↔ -x ∈ S')
    (hS'_zero : (0 : R3) ∈ interior S')
    (hB : Metric.closedBall (0 : R3) 1 ⊆ S')
    {v : R3} (hv_norm : ‖v‖ = 1) (hv_fr : v ∈ frontier S') :
    ∀ x ∈ S', |inner ℝ v x| ≤ 1 := by
  have hv_not_int : v ∉ interior S' := hv_fr.2
  obtain ⟨f, hf⟩ :=
    geometric_hahn_banach_open_point hS'.2.1.interior isOpen_interior hv_not_int
  let n : R3 := (InnerProductSpace.toDual ℝ R3).symm f
  have hfn : ∀ y : R3, f y = inner ℝ n y := fun y => by
    have h1 := InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (E := R3) (x := n) (y := y)
    have h2 : InnerProductSpace.toDual ℝ R3 n = f :=
      (InnerProductSpace.toDual ℝ R3).apply_symm_apply f
    rw [h2] at h1
    exact h1
  have hf0 : 0 < inner ℝ n v := by
    have h := hf 0 hS'_zero
    rw [hfn 0, hfn v, inner_zero_right] at h
    exact h
  have hn_ne : n ≠ 0 := by
    intro h0
    rw [h0, inner_zero_left] at hf0
    exact lt_irrefl 0 hf0
  have hn_pos : 0 < ‖n‖ := norm_pos_iff.mpr hn_ne
  let u : R3 := ‖n‖⁻¹ • n
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn_pos), inv_mul_cancel₀ hn_pos.ne']
  have hu_int : ∀ y ∈ interior S', inner ℝ u y < inner ℝ u v := by
    intro y hy
    have h := hf y hy
    rw [hfn y, hfn v] at h
    simp only [u, inner_smul_left, RCLike.conj_to_real]
    exact mul_lt_mul_of_pos_left h (inv_pos.mpr hn_pos)
  have hu_le : ∀ x ∈ S', inner ℝ u x ≤ inner ℝ u v := by
    intro x hx
    have ht : ∀ k : ℕ, inner ℝ u (((1 : ℝ) - 1 / ((k : ℝ) + 2)) • x) < inner ℝ u v := by
      intro k
      have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      have hk_le : 1 / ((k : ℝ) + 2) ≤ 1 := by
        rw [div_le_one (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
        linarith
      have hmem : (1 / ((k : ℝ) + 2)) • (0 : R3) + (1 - 1 / ((k : ℝ) + 2)) • x ∈ interior S' :=
        hS'.2.1.combo_interior_self_mem_interior hS'_zero hx hk_pos (by linarith) (by ring)
      rw [smul_zero, zero_add] at hmem
      exact hu_int _ hmem
    have htend : Tendsto (fun k : ℕ => inner ℝ u (((1 : ℝ) - 1 / ((k : ℝ) + 2)) • x))
        atTop (𝓝 (inner ℝ u x)) := by
      have h1 : Tendsto (fun k : ℕ => (1 : ℝ) - 1 / ((k : ℝ) + 2)) atTop (𝓝 1) := by
        have h0_raw : Tendsto (fun k : ℕ => (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        have h0_eq : (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) =
            fun k : ℕ => (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) := by
          funext k
          push_cast
          ring
        have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
          rw [h0_eq]
          exact h0_raw
        simpa using tendsto_const_nhds.sub h0
      have h2 : Tendsto (fun k : ℕ => ((1 : ℝ) - 1 / ((k : ℝ) + 2)) • x) atTop (𝓝 ((1 : ℝ) • x)) :=
        h1.smul_const x
      rw [one_smul] at h2
      exact (continuous_const.inner (𝕜 := ℝ) continuous_id).continuousAt.tendsto.comp h2
    exact le_of_tendsto htend (Eventually.of_forall fun k => le_of_lt (ht k))
  have hu_mem : u ∈ S' := hB (by rw [Metric.mem_closedBall, dist_zero_right, hu_norm])
  have h1 : (1 : ℝ) ≤ inner ℝ u v := by
    have h := hu_le u hu_mem
    rwa [real_inner_self_eq_norm_sq, hu_norm, one_pow] at h
  have h2 : inner ℝ u v ≤ 1 := by
    calc inner ℝ u v ≤ |inner ℝ u v| := le_abs_self _
      _ ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
      _ = 1 := by rw [hu_norm, hv_norm, mul_one]
  have huv_eq : inner ℝ u v = 1 := le_antisymm h2 h1
  have huv : u = v := by
    have hsq : ‖u - v‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hu_norm, hv_norm, huv_eq]
      ring
    have hzero : ‖u - v‖ = 0 := sq_eq_zero_iff.mp hsq
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  rw [huv] at hu_le
  intro x hx
  have hpos : inner ℝ v x ≤ 1 := by
    have h := hu_le x hx
    rwa [real_inner_self_eq_norm_sq, hv_norm, one_pow] at h
  have hneg : -inner ℝ v x ≤ 1 := by
    have h := hu_le (-x) ((hS'_symm x).mp hx)
    rwa [inner_neg_right, real_inner_self_eq_norm_sq, hv_norm, one_pow] at h
  exact abs_le.mpr ⟨by linarith, hpos⟩

/-- If `B³ ⊆ S'` is maximal-volume inscribed in a convex body `S'`, then `S² ∩ ∂S'` is nonempty. -/
private lemma contact_nonempty_of_maximal {S' : Set R3}
    (hS' : IsConvexBody S')
    (hS'_zero : (0 : R3) ∈ interior S')
    (hB : Metric.closedBall (0 : R3) 1 ⊆ S')
    (hmax : ∀ T : Mat3, matApply T '' Metric.closedBall (0 : R3) 1 ⊆ S' → |matDet T| ≤ 1) :
    (Metric.sphere (0 : R3) 1 ∩ frontier S').Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hball_int : Metric.closedBall (0 : R3) 1 ⊆ interior S' := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    by_cases h1 : ‖x‖ = 1
    · have hxs : x ∈ Metric.sphere (0 : R3) 1 := by
        rw [Metric.mem_sphere, dist_zero_right]; exact h1
      have hxS : x ∈ S' := hB (by rw [Metric.mem_closedBall, dist_zero_right]; exact hx)
      have hx_nfr : x ∉ frontier S' := by
        intro hfr
        have : x ∈ Metric.sphere (0 : R3) 1 ∩ frontier S' := ⟨hxs, hfr⟩
        rw [hemp] at this
        exact this
      rw [frontier, hS'.1.isClosed.closure_eq] at hx_nfr
      simp only [Set.mem_sdiff, hxS, true_and, not_not] at hx_nfr
      exact hx_nfr
    · by_cases h0 : x = 0
      · rwa [h0]
      · have hlt : ‖x‖ < 1 := lt_of_le_of_ne hx h1
        have hpos : 0 < ‖x‖ := norm_pos_iff.mpr h0
        let u : R3 := ‖x‖⁻¹ • x
        have hu_norm : ‖u‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
        have huS : u ∈ S' := hB (by rw [Metric.mem_closedBall, dist_zero_right, hu_norm])
        have hcombo : (1 - ‖x‖) • (0 : R3) + ‖x‖ • u ∈ interior S' :=
          hS'.2.1.combo_interior_self_mem_interior hS'_zero huS (by linarith) (le_of_lt hpos) (by ring)
        have hx_eq : (1 - ‖x‖) • (0 : R3) + ‖x‖ • u = x := by
          rw [smul_zero, zero_add]
          simp [u, smul_smul, mul_inv_cancel₀ hpos.ne']
        rwa [hx_eq] at hcombo
  obtain ⟨δ, hδ, hthick⟩ :=
    (isCompact_closedBall (0 : R3) 1).exists_thickening_subset_open isOpen_interior hball_int
  let α : ℝ := 1 + δ / 2
  have hα_gt : 1 < α := by dsimp only [α]; linarith
  have hT_sub : matApply (α • matOne) '' Metric.closedBall (0 : R3) 1 ⊆ S' := by
    rintro _ ⟨x, hx, rfl⟩
    rw [matApply_smul, matApply_matOne]
    have hx_norm : ‖x‖ ≤ 1 := by rwa [Metric.mem_closedBall, dist_zero_right] at hx
    have hmem_thick : α • x ∈ Metric.thickening δ (Metric.closedBall (0 : R3) 1) := by
      rw [Metric.mem_thickening_iff]
      refine ⟨x, hx, ?_⟩
      rw [dist_eq_norm]
      have hsub : α • x - x = (δ / 2) • x := by
        simp only [α, add_smul, one_smul, add_sub_cancel_left]
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < δ / 2)]
      nlinarith
    exact interior_subset (hthick hmem_thick)
  have hdet_le := hmax (α • matOne) hT_sub
  rw [matDet_smul, matDet_matOne, mul_one, abs_of_pos (by positivity : 0 < α ^ 3)] at hdet_le
  have hα2 : (1 : ℝ) < α ^ 2 := by nlinarith
  have hgt : (1 : ℝ) < α ^ 3 := by nlinarith
  linarith

/-- Separation step of John's theorem: `(1/3) • I₃` lies in the convex hull of `{v vᵀ | v ∈ S² ∩ ∂S'}`. -/
private lemma one_third_matOne_mem_convexHull_contact {S' : Set R3}
    (hS' : IsConvexBody S')
    (hS'_zero : (0 : R3) ∈ interior S')
    (hB : Metric.closedBall (0 : R3) 1 ⊆ S')
    (hmax : ∀ T : Mat3, matApply T '' Metric.closedBall (0 : R3) 1 ⊆ S' → |matDet T| ≤ 1) :
    (1 / 3 : ℝ) • matOne ∈
      convexHull ℝ (rankOne '' (Metric.sphere (0 : R3) 1 ∩ frontier S')) := by
  let C : Set R3 := Metric.sphere (0 : R3) 1 ∩ frontier S'
  have hC_comp : IsCompact C :=
    (isCompact_sphere (0 : R3) 1).inter_right isClosed_frontier
  let Q : Set Mat3 := convexHull ℝ (rankOne '' C)
  have hQ_comp : IsCompact Q :=
    isCompact_convexHull_mat3 (hC_comp.image continuous_rankOne)
  by_contra hnotmem
  obtain ⟨f, u, hfu, huI⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hQ_comp.isClosed hnotmem
  let A : Mat3 := (InnerProductSpace.toDual ℝ Mat3).symm f
  have hfA : ∀ X : Mat3, f X = inner ℝ A X := fun X => by
    have h1 := InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (E := Mat3) (x := A) (y := X)
    have h2 : InnerProductSpace.toDual ℝ Mat3 A = f :=
      (InnerProductSpace.toDual ℝ Mat3).apply_symm_apply f
    rw [h2] at h1
    exact h1
  let δ : ℝ := f ((1 / 3 : ℝ) • matOne) - u
  have hδ : 0 < δ := sub_pos.mpr huI
  have hfI : f ((1 / 3 : ℝ) • matOne) = (1 / 3 : ℝ) * matTrace A := by
    rw [hfA, inner_smul_right, inner_mat3_matOne]
  let A₀ : Mat3 := A - ((1 / 3 : ℝ) * matTrace A - δ / 2) • matOne
  have htrA₀ : matTrace A₀ = (3 / 2 : ℝ) * δ := by
    dsimp only [A₀]
    rw [matTrace_sub, matTrace_smul, matTrace_matOne]
    ring
  have hneg_C : ∀ v ∈ C, inner ℝ v (matApply A₀ v) < -δ / 2 := by
    intro v hv
    have hv_norm : ‖v‖ = 1 := by
      have := hv.1
      rwa [Metric.mem_sphere, dist_zero_right] at this
    have hvQ : rankOne v ∈ Q := subset_convexHull ℝ _ ⟨v, hv, rfl⟩
    have hfv : inner ℝ A (rankOne v) < u := by
      rw [← hfA]
      exact hfu _ hvQ
    have h1 : inner ℝ matOne (rankOne v) = 1 := by
      rw [inner_mat3_rankOne, matApply_matOne, real_inner_self_eq_norm_sq, hv_norm, one_pow]
    rw [← inner_mat3_rankOne]
    dsimp only [A₀]
    rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, h1, mul_one]
    have hu_eq : u = (1 / 3 : ℝ) * matTrace A - δ := by linarith [hfI]
    linarith
  -- Perturbation claim: `(I + ε A₀)(B³) ⊆ S'` for all sufficiently small `ε > 0`.
  have hperturb : ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      matApply (matOne + ε • A₀) '' Metric.closedBall (0 : R3) 1 ⊆ S' := by
    by_contra hfail
    push Not at hfail
    have hex : ∀ k : ℕ, ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / ((k : ℝ) + 1) ∧
        ∃ u : R3, u ∈ Metric.sphere (0 : R3) 1 ∧ matApply (matOne + ε • A₀) u ∉ S' := by
      intro k
      obtain ⟨ε, hεpos, hεle, hnsub⟩ := hfail (1 / ((k : ℝ) + 1)) (by positivity)
      rw [Set.not_subset] at hnsub
      rcases hnsub with ⟨_, ⟨x, hx, rfl⟩, hx_nmem⟩
      have hx_ne : x ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hx_nmem
        exact hx_nmem (interior_subset hS'_zero)
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
      have hx_le : ‖x‖ ≤ 1 := by rwa [Metric.mem_closedBall, dist_zero_right] at hx
      let w : R3 := ‖x‖⁻¹ • x
      have hw_sph : w ∈ Metric.sphere (0 : R3) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hx_pos), inv_mul_cancel₀ hx_pos.ne']
      have hw_nmem : matApply (matOne + ε • A₀) w ∉ S' := by
        intro hw_mem
        have hcombo : (1 - ‖x‖) • (0 : R3) + ‖x‖ • matApply (matOne + ε • A₀) w ∈ S' :=
          hS'.2.1 (interior_subset hS'_zero) hw_mem (by linarith) (le_of_lt hx_pos) (by ring)
        rw [smul_zero, zero_add, ← map_smul] at hcombo
        have hxw : ‖x‖ • w = x := by simp [w, smul_smul, mul_inv_cancel₀ hx_pos.ne']
        rw [hxw] at hcombo
        exact hx_nmem hcombo
      exact ⟨ε, hεpos, hεle, w, hw_sph, hw_nmem⟩
    choose ε hεpos hεle u hu_sph hu_nmem using hex
    obtain ⟨u_star, hu_star_sph, φ, hφ_mono, hu_tend⟩ :=
      (isCompact_sphere (0 : R3) 1).tendsto_subseq hu_sph
    have hε_tend : Tendsto (fun k => ε (φ k)) atTop (𝓝 0) := by
      refine squeeze_zero (fun k => le_of_lt (hεpos (φ k))) (fun k => ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      calc ε (φ k) ≤ 1 / ((φ k : ℝ) + 1) := hεle (φ k)
        _ ≤ 1 / ((k : ℝ) + 1) := by
            gcongr
            exact_mod_cast hφ_mono.id_le k
    let y : ℕ → R3 := fun k => matApply (matOne + ε (φ k) • A₀) (u (φ k))
    have hy_eq : ∀ k, y k = u (φ k) + ε (φ k) • matApply A₀ (u (φ k)) := fun k => by
      simp only [y, matApply_add, matApply_matOne, matApply_smul]
    have hy_tend : Tendsto y atTop (𝓝 u_star) := by
      have hA_tend : Tendsto (fun k => matApply A₀ (u (φ k))) atTop (𝓝 (matApply A₀ u_star)) :=
        (matApply A₀).continuous.continuousAt.tendsto.comp hu_tend
      have hterm : Tendsto (fun k => ε (φ k) • matApply A₀ (u (φ k))) atTop (𝓝 (0 : R3)) := by
        simpa using hε_tend.smul hA_tend
      have hy_fn : y = fun k => u (φ k) + ε (φ k) • matApply A₀ (u (φ k)) := funext hy_eq
      rw [hy_fn]
      simpa using hu_tend.add hterm
    have hu_star_C : u_star ∈ C := by
      refine ⟨hu_star_sph, ?_⟩
      rw [frontier, hS'.1.isClosed.closure_eq]
      refine ⟨hB (Metric.sphere_subset_closedBall hu_star_sph), ?_⟩
      intro hint
      have hev : ∀ᶠ k in atTop, y k ∈ interior S' :=
        hy_tend.eventually (isOpen_interior.mem_nhds hint)
      rcases hev.exists with ⟨k, hk⟩
      exact hu_nmem (φ k) (interior_subset hk)
    have hneg_star : inner ℝ u_star (matApply A₀ u_star) < -δ / 2 := hneg_C u_star hu_star_C
    let q : ℕ → ℝ := fun k =>
      2 * inner ℝ (u (φ k)) (matApply A₀ (u (φ k))) + ε (φ k) * ‖matApply A₀ (u (φ k))‖ ^ 2
    have hq_tend : Tendsto q atTop (𝓝 (2 * inner ℝ u_star (matApply A₀ u_star))) := by
      have hA_tend : Tendsto (fun k => matApply A₀ (u (φ k))) atTop (𝓝 (matApply A₀ u_star)) :=
        (matApply A₀).continuous.continuousAt.tendsto.comp hu_tend
      have h1 : Tendsto (fun k => 2 * inner ℝ (u (φ k)) (matApply A₀ (u (φ k)))) atTop
          (𝓝 (2 * inner ℝ u_star (matApply A₀ u_star))) :=
        tendsto_const_nhds.mul (hu_tend.inner hA_tend)
      have h2 : Tendsto (fun k => ε (φ k) * ‖matApply A₀ (u (φ k))‖ ^ 2) atTop (𝓝 0) := by
        simpa using hε_tend.mul ((hA_tend.norm).pow 2)
      simpa [q] using h1.add h2
    have hq_neg : ∀ᶠ k in atTop, q k < 0 :=
      hq_tend.eventually (Iio_mem_nhds (by linarith))
    rcases hq_neg.exists with ⟨k, hk⟩
    have hy_norm_sq : ‖y k‖ ^ 2 < 1 := by
      rw [hy_eq k, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (hεpos (φ k))]
      have hun : ‖u (φ k)‖ = 1 := by
        have := hu_sph (φ k)
        rwa [Metric.mem_sphere, dist_zero_right] at this
      rw [hun, one_pow]
      have hcalc : 1 + 2 * (ε (φ k) * inner ℝ (u (φ k)) (matApply A₀ (u (φ k)))) +
          (ε (φ k) * ‖matApply A₀ (u (φ k))‖) ^ 2 = 1 + ε (φ k) * q k := by
        dsimp only [q]; ring
      rw [hcalc]
      nlinarith [hεpos (φ k)]
    have hy_norm : ‖y k‖ ≤ 1 := by
      nlinarith [norm_nonneg (y k)]
    have hy_mem : y k ∈ S' := hB (by rw [Metric.mem_closedBall, dist_zero_right]; exact hy_norm)
    exact hu_nmem (φ k) hy_mem
  -- Choose small `ε ∈ (0, ε₀]` where `det (I + ε A₀) > 1`, contradicting maximality.
  rcases hperturb with ⟨ε₀, hε₀, hpert⟩
  rcases matDet_one_add_smul_expansion A₀ with ⟨c₂, c₃, hdet_exp⟩
  let M : ℝ := |c₂| + |c₃| + 1
  have hM_pos : 0 < M := by positivity
  have htr_pos : 0 < matTrace A₀ := by linarith
  let ε : ℝ := min ε₀ (min 1 (matTrace A₀ / (2 * M)))
  have hε_pos : 0 < ε := lt_min hε₀ (lt_min one_pos (by positivity))
  have hε_le₀ : ε ≤ ε₀ := min_le_left _ _
  have hε_le1 : ε ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_leM : ε ≤ matTrace A₀ / (2 * M) := (min_le_right _ _).trans (min_le_right _ _)
  have hdet_gt : 1 < matDet (matOne + ε • A₀) := by
    rw [hdet_exp ε]
    have hrem : |ε ^ 2 * c₂ + ε ^ 3 * c₃| ≤ ε ^ 2 * M := by
      calc |ε ^ 2 * c₂ + ε ^ 3 * c₃|
          ≤ |ε ^ 2 * c₂| + |ε ^ 3 * c₃| := abs_add_le _ _
        _ = ε ^ 2 * |c₂| + ε ^ 3 * |c₃| := by
            rw [abs_mul, abs_mul, abs_of_pos (pow_pos hε_pos 2), abs_of_pos (pow_pos hε_pos 3)]
        _ ≤ ε ^ 2 * |c₂| + ε ^ 2 * |c₃| := by
            have : ε ^ 3 ≤ ε ^ 2 := by nlinarith
            gcongr
        _ ≤ ε ^ 2 * M := by
            dsimp only [M]
            nlinarith
    have hrem_lt : ε ^ 2 * M ≤ ε * (matTrace A₀ / 2) := by
      have h1 : ε * M ≤ matTrace A₀ / 2 := by
        have := mul_le_mul_of_nonneg_right hε_leM (le_of_lt hM_pos)
        calc ε * M ≤ matTrace A₀ / (2 * M) * M := this
          _ = matTrace A₀ / 2 := by field_simp
      nlinarith
    have hlo : -(ε ^ 2 * M) ≤ ε ^ 2 * c₂ + ε ^ 3 * c₃ := (abs_le.mp hrem).1
    nlinarith
  have hdet_le := hmax (matOne + ε • A₀) (hpert ε hε_pos hε_le₀)
  have hgt_abs : 1 < |matDet (matOne + ε • A₀)| :=
    lt_of_lt_of_le hdet_gt (le_abs_self _)
  linarith

/-- **Theorem 5.2 (John's decomposition for centrally symmetric bodies)**:
Every centrally symmetric convex body `S ⊂ ℝ³` (`0 ∈ int S`) admits an invertible linear
normalization `S̃ = M⁻¹(S)` containing `B³` together with `r ≥ 3` pairwise noncollinear
unit contact vectors `v_s ∈ S² ∩ ∂S̃` and positive weights `c_s > 0` summing to `3`
giving a resolution of the identity `⟨x, y⟩ = ∑ c_s ⟨v_s, x⟩ ⟨v_s, y⟩` and `|⟨v_s, x⟩| ≤ 1`
on `S̃`. -/
theorem john_decomposition_symm {S : Set R3}
    (hS : IsConvexBody S)
    (hS_symm : ∀ x : R3, x ∈ S ↔ -x ∈ S)
    (hS_zero : (0 : R3) ∈ interior S) :
    ∃ (M : R3 ≃L[ℝ] R3),
      let S' := M.symm '' S
      Metric.closedBall (0 : R3) 1 ⊆ S' ∧
      IsConvexBody S' ∧
      (∀ x : R3, x ∈ S' ↔ -x ∈ S') ∧
      (0 : R3) ∈ interior S' ∧
      ∃ (r : ℕ) (v : Fin r → R3) (c : Fin r → ℝ),
        3 ≤ r ∧
        (∀ s : Fin r, ‖v s‖ = 1 ∧ v s ∈ frontier S') ∧
        (∀ s t : Fin r, s ≠ t → v s ≠ v t ∧ v s ≠ -(v t)) ∧
        (∀ s : Fin r, 0 < c s) ∧
        (∑ s : Fin r, c s = 3) ∧
        (∀ x y : R3, inner ℝ x y = ∑ s : Fin r, c s * inner ℝ (v s) x * inner ℝ (v s) y) ∧
        (∀ s : Fin r, ∀ x ∈ S', |inner ℝ (v s) x| ≤ 1) := by
  -- Step 1: Compactness of `ℳ = {M : Mat3 | M(B³) ⊆ S}` and maximization of `|det M|`.
  let ℳ : Set Mat3 := {M : Mat3 | matApply M '' Metric.closedBall (0 : R3) 1 ⊆ S}
  have hℳ_closed : IsClosed ℳ := by
    have hEq : ℳ = ⋂ x ∈ Metric.closedBall (0 : R3) 1, (fun M : Mat3 => matApply M x) ⁻¹' S := by
      ext M
      simp [ℳ, Set.subset_def]
    rw [hEq]
    exact isClosed_biInter fun x _ => hS.1.isClosed.preimage (continuous_matApply_fst x)
  have hℳ_bdd : Bornology.IsBounded ℳ := by
    rcases hS.1.isBounded.subset_closedBall (0 : R3) with ⟨R₀, hR₀⟩
    have hR₀_nonneg : 0 ≤ R₀ := by
      have := hR₀ (interior_subset hS_zero)
      rw [Metric.mem_closedBall, dist_zero_right, norm_zero] at this
      exact this
    refine (Metric.isBounded_closedBall (x := (0 : Mat3)) (r := 3 * R₀)).subset fun M hM => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have hcoord : ∀ i j : Fin 3, |M (i, j)| ≤ R₀ := by
      intro i j
      let ej : R3 := WithLp.toLp 2 (Pi.single j (1 : ℝ))
      have hej_norm : ‖ej‖ = 1 := by
        rw [EuclideanSpace.norm_eq]
        have hsum : ∑ k : Fin 3, ‖(Pi.single j (1 : ℝ) : Fin 3 → ℝ) k‖ ^ 2 = 1 := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        change Real.sqrt (∑ k : Fin 3, ‖(Pi.single j (1 : ℝ) : Fin 3 → ℝ) k‖ ^ 2) = 1
        rw [hsum, Real.sqrt_one]
      have hej_mem : ej ∈ Metric.closedBall (0 : R3) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, hej_norm]
      have hMej_S : matApply M ej ∈ S := hM ⟨ej, hej_mem, rfl⟩
      have hMej_norm : ‖matApply M ej‖ ≤ R₀ := by
        have := hR₀ hMej_S
        rwa [Metric.mem_closedBall, dist_zero_right] at this
      have hval : (matApply M ej) i = M (i, j) := by
        rw [matApply_apply_coord]
        rw [Finset.sum_eq_single j]
        · change M (i, j) * (Pi.single j (1 : ℝ) : Fin 3 → ℝ) j = M (i, j)
          simp
        · intro k _ hkj
          change M (i, k) * (Pi.single j (1 : ℝ) : Fin 3 → ℝ) k = 0
          simp [Pi.single_eq_of_ne hkj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      calc |M (i, j)| = |(matApply M ej) i| := by rw [hval]
        _ ≤ ‖matApply M ej‖ := PiLp.norm_apply_le (matApply M ej) i
        _ ≤ R₀ := hMej_norm
    rw [EuclideanSpace.norm_eq]
    have hsq : ∑ p : Fin 3 × Fin 3, ‖M p‖ ^ 2 ≤ (3 * R₀) ^ 2 := by
      have hterm : ∀ p : Fin 3 × Fin 3, ‖M p‖ ^ 2 ≤ R₀ ^ 2 := fun p => by
        rw [Real.norm_eq_abs]
        have := hcoord p.1 p.2
        nlinarith [abs_nonneg (M p)]
      calc ∑ p : Fin 3 × Fin 3, ‖M p‖ ^ 2
          ≤ ∑ _p : Fin 3 × Fin 3, R₀ ^ 2 := Finset.sum_le_sum fun p _ => hterm p
        _ = 9 * R₀ ^ 2 := by simp
        _ = (3 * R₀) ^ 2 := by ring
    calc Real.sqrt (∑ p : Fin 3 × Fin 3, ‖M p‖ ^ 2)
        ≤ Real.sqrt ((3 * R₀) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 3 * R₀ := Real.sqrt_sq (by linarith)
  have hℳ_comp : IsCompact ℳ := Metric.isCompact_of_isClosed_isBounded hℳ_closed hℳ_bdd
  -- Exhibit a positive-determinant matrix in `ℳ`.
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hS_zero
  rcases hS_zero with ⟨r₀, hr₀, hr₀_ball⟩
  let r₁ : ℝ := r₀ / 2
  have hr₁_pos : 0 < r₁ := by positivity
  have hr₁_mem : r₁ • matOne ∈ ℳ := by
    rintro _ ⟨x, hx, rfl⟩
    rw [matApply_smul, matApply_matOne]
    apply hr₀_ball
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr₁_pos]
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    dsimp only [r₁]
    nlinarith [norm_nonneg x]
  obtain ⟨Mstar, hMstar_mem, hMstar_max⟩ :=
    hℳ_comp.exists_isMaxOn ⟨r₁ • matOne, hr₁_mem⟩ (continuous_abs.comp continuous_matDet).continuousOn
  have hdet_pos : 0 < |matDet Mstar| := by
    have h1 : |matDet (r₁ • matOne)| ≤ |matDet Mstar| := hMstar_max hr₁_mem
    rw [matDet_smul, matDet_matOne, mul_one, abs_of_pos (by positivity : 0 < r₁ ^ 3)] at h1
    exact lt_of_lt_of_le (by positivity) h1
  have hdet_ne : matDet Mstar ≠ 0 := abs_pos.mp hdet_pos
  -- Step 2: Normalize `S' := M.symm '' S`.
  let M : R3 ≃L[ℝ] R3 := matEquiv Mstar hdet_ne
  let S' : Set R3 := M.symm '' S
  have hB : Metric.closedBall (0 : R3) 1 ⊆ S' := by
    intro x hx
    exact ⟨M x, hMstar_mem ⟨x, hx, rfl⟩, M.symm_apply_apply x⟩
  have hS' : IsConvexBody S' := isConvexBody_image_linearEquiv hS M.symm
  have hS'_symm : ∀ x : R3, x ∈ S' ↔ -x ∈ S' := by
    intro x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨-y, (hS_symm y).mp hy, map_neg M.symm y⟩
    · rintro ⟨y, hy, hyx⟩
      refine ⟨-y, (hS_symm y).mp hy, ?_⟩
      rw [map_neg, hyx, neg_neg]
  have hS'_zero : (0 : R3) ∈ interior S' := by
    have hsub : Metric.ball (0 : R3) 1 ⊆ S' := Metric.ball_subset_closedBall.trans hB
    exact mem_interior.mpr ⟨Metric.ball (0 : R3) 1, hsub, isOpen_ball, Metric.mem_ball_self zero_lt_one⟩
  have hmax_S' : ∀ T : Mat3, matApply T '' Metric.closedBall (0 : R3) 1 ⊆ S' → |matDet T| ≤ 1 := by
    intro T hT
    have hMT_mem : ofMat (toMat Mstar * toMat T) ∈ ℳ := by
      rintro _ ⟨x, hx, rfl⟩
      rw [matApply_mul]
      have hTx : matApply T x ∈ S' := hT ⟨x, hx, rfl⟩
      rcases hTx with ⟨y, hy, hyEq⟩
      have : matApply Mstar (matApply T x) = y := by
        change M (matApply T x) = y
        rw [← hyEq, M.apply_symm_apply]
      rwa [this]
    have hle : |matDet (ofMat (toMat Mstar * toMat T))| ≤ |matDet Mstar| := hMstar_max hMT_mem
    rw [matDet_mul, abs_mul] at hle
    nlinarith
  -- Step 3: Apply separation to obtain `(1/3) • matOne ∈ convexHull (rankOne '' C)`.
  have hmem_hull := one_third_matOne_mem_convexHull_contact hS' hS'_zero hB hmax_S'
  obtain ⟨ι, hfin, z, w, hz_range, hz_ind, hw_pos, hw_sum, hz_comb⟩ :=
    eq_pos_convex_span_of_mem_convexHull hmem_hull
  let r : ℕ := Fintype.card ι
  let e : Fin r ≃ ι := (Fintype.equivFin ι).symm
  have hex_v : ∀ s : Fin r, ∃ u : R3, u ∈ Metric.sphere (0 : R3) 1 ∩ frontier S' ∧
      rankOne u = z (e s) := fun s => hz_range ⟨e s, rfl⟩
  choose v hv_mem hv_eq using hex_v
  let c : Fin r → ℝ := fun s => 3 * w (e s)
  have hc_pos : ∀ s : Fin r, 0 < c s := fun s => by
    dsimp only [c]; linarith [hw_pos (e s)]
  have hc_sum : ∑ s : Fin r, c s = 3 := by
    dsimp only [c]
    rw [← Finset.mul_sum, Equiv.sum_comp e w, hw_sum, mul_one]
  have hmat_sum : ∑ s : Fin r, c s • rankOne (v s) = matOne := by
    have h1 : ∑ s : Fin r, c s • rankOne (v s) = (3 : ℝ) • ∑ s : Fin r, w (e s) • z (e s) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      dsimp only [c]
      rw [hv_eq s, mul_smul]
    rw [h1, Equiv.sum_comp e (fun i => w i • z i), hz_comb, smul_smul]
    norm_num
  have hv_spec : ∀ s : Fin r, ‖v s‖ = 1 ∧ v s ∈ frontier S' := fun s =>
    ⟨by have := (hv_mem s).1; rwa [Metric.mem_sphere, dist_zero_right] at this, (hv_mem s).2⟩
  have hv_noncol : ∀ s t : Fin r, s ≠ t → v s ≠ v t ∧ v s ≠ -(v t) := by
    intro s t hst
    have hneq : rankOne (v s) ≠ rankOne (v t) := by
      rw [hv_eq s, hv_eq t]
      exact fun h => hst (e.injective (hz_ind.injective h))
    rw [ne_eq, rankOne_eq_iff (hv_spec s).1 (hv_spec t).1, not_or] at hneq
    exact hneq
  have hdecomp : ∀ x y : R3,
      inner ℝ x y = ∑ s : Fin r, c s * inner ℝ (v s) x * inner ℝ (v s) y := by
    intro x y
    have hcoord : ∀ i j : Fin 3,
        ∑ s : Fin r, c s * (v s i * v s j) = if i = j then (1 : ℝ) else 0 := by
      intro i j
      have h := congr_arg (fun X : Mat3 => X (i, j)) hmat_sum
      have hlhs : (∑ s : Fin r, c s • rankOne (v s)) (i, j) =
          ∑ s : Fin r, c s * (v s i * v s j) := by
        simp [rankOne]
      have hrhs : matOne (i, j) = if i = j then (1 : ℝ) else 0 := by
        simp [matOne, ofMat, Matrix.one_apply]
      dsimp only at h
      rw [hlhs, hrhs] at h
      exact h
    calc inner ℝ x y
        = ∑ i : Fin 3, x i * y i := by
            rw [PiLp.inner_apply]
            refine Finset.sum_congr rfl fun i _ => by simp [mul_comm]
      _ = ∑ i : Fin 3, ∑ j : Fin 3, (if i = j then (1 : ℝ) else 0) * (x i * y j) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp
      _ = ∑ i : Fin 3, ∑ j : Fin 3, (∑ s : Fin r, c s * (v s i * v s j)) * (x i * y j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [hcoord i j]
      _ = ∑ s : Fin r, c s * (∑ i : Fin 3, v s i * x i) * (∑ j : Fin 3, v s j * y j) := by
            simp_rw [Finset.sum_mul]
            trans (∑ i : Fin 3, ∑ s : Fin r, ∑ j : Fin 3, c s * (v s i * v s j) * (x i * y j))
            · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun s _ => ?_
              simp only [Fin.sum_univ_three]
              ring
      _ = ∑ s : Fin r, c s * inner ℝ (v s) x * inner ℝ (v s) y := by
            refine Finset.sum_congr rfl fun s _ => ?_
            have hx : inner ℝ (v s) x = ∑ i : Fin 3, v s i * x i := by
              rw [PiLp.inner_apply]
              refine Finset.sum_congr rfl fun i _ => by simp [mul_comm]
            have hy : inner ℝ (v s) y = ∑ j : Fin 3, v s j * y j := by
              rw [PiLp.inner_apply]
              refine Finset.sum_congr rfl fun j _ => by simp [mul_comm]
            rw [hx, hy]
  have hr_ge : 3 ≤ r := by
    by_contra hlt
    push Not at hlt
    let L : R3 →ₗ[ℝ] (Fin r → ℝ) :=
      { toFun := fun x s => inner ℝ (v s) x
        map_add' := fun x y => by ext s; exact inner_add_right (v s) x y
        map_smul' := fun a x => by ext s; simp [inner_smul_right] }
    have hker : LinearMap.ker L ≠ ⊥ := by
      intro hbot
      have hinj : Function.Injective L := LinearMap.ker_eq_bot.mp hbot
      have hle : Module.finrank ℝ R3 ≤ Module.finrank ℝ (Fin r → ℝ) :=
        LinearMap.finrank_le_finrank_of_injective hinj
      rw [finrank_euclideanSpace_fin, Module.finrank_fin_fun] at hle
      omega
    obtain ⟨x, hxker, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    have hzero : ∀ s : Fin r, inner ℝ (v s) x = 0 := fun s =>
      congr_fun (LinearMap.mem_ker.mp hxker) s
    have hxx : inner ℝ x x = 0 := by
      rw [hdecomp x x]
      exact Finset.sum_eq_zero fun s _ => by simp [hzero s]
    exact hxne (inner_self_eq_zero.mp hxx)
  have hsupport : ∀ s : Fin r, ∀ x ∈ S', |inner ℝ (v s) x| ≤ 1 := fun s =>
    contact_abs_inner_le_one hS' hS'_symm hS'_zero hB (hv_spec s).1 (hv_spec s).2
  exact ⟨M, hB, hS', hS'_symm, hS'_zero, r, v, c, hr_ge, hv_spec, hv_noncol, hc_pos, hc_sum,
    hdecomp, hsupport⟩

end

end Hadwiger3D
