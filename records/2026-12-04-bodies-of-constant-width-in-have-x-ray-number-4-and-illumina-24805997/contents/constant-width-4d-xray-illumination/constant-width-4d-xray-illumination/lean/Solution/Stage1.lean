import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Instances.Matrix

open Set Metric Filter Topology
open scoped Pointwise Matrix

namespace ConstantWidth4D

noncomputable section

/-- 4-dimensional Euclidean space `ℝ⁴`. -/
abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The special orthogonal group `SO(4)`. -/
abbrev SO4 := Matrix.specialOrthogonalGroup (Fin 4) ℝ

/-- Standard basis vector `e_j ∈ ℝ⁴`. -/
def basis4 (j : Fin 4) : E4 := EuclideanSpace.single j (1 : ℝ)

lemma basis4_norm (j : Fin 4) : ‖basis4 j‖ = 1 := by
  simp [basis4]

lemma basis4_ne_zero (j : Fin 4) : basis4 j ≠ 0 := by
  intro h; have := basis4_norm j; rw [h, norm_zero] at this; norm_num at this

lemma inner_basis4 (j : Fin 4) (u : E4) : inner ℝ (basis4 j) u = u j := by
  simp [basis4, EuclideanSpace.inner_single_left]

lemma sum_inner_basis4_sq (u : E4) : ∑ j : Fin 4, (inner ℝ (basis4 j) u) ^ 2 = ‖u‖ ^ 2 := by
  have h := EuclideanSpace.norm_sq_eq u
  rw [h]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_basis4, Real.norm_eq_abs, sq_abs]

/-- Action of `Q ∈ SO(4)` on `u ∈ ℝ⁴`. -/
def actSO4 (Q : SO4) (u : E4) : E4 :=
  (EuclideanSpace.equiv (Fin 4) ℝ).symm (Q.1.mulVec (EuclideanSpace.equiv (Fin 4) ℝ u))

lemma actSO4_apply (Q : SO4) (u : E4) (i : Fin 4) :
    actSO4 Q u i = ∑ j : Fin 4, Q.1 i j * u j := by
  simp [actSO4, Matrix.mulVec, dotProduct]

lemma actSO4_one (u : E4) : actSO4 1 u = u := by
  ext i; simp [actSO4]

lemma actSO4_mul (Q₁ Q₂ : SO4) (u : E4) : actSO4 (Q₁ * Q₂) u = actSO4 Q₁ (actSO4 Q₂ u) := by
  rw [actSO4, actSO4, actSO4, Submonoid.coe_mul, ContinuousLinearEquiv.apply_symm_apply,
    Matrix.mulVec_mulVec]

lemma actSO4_add (Q : SO4) (u v : E4) : actSO4 Q (u + v) = actSO4 Q u + actSO4 Q v := by
  ext i; simp [actSO4_apply, mul_add, Finset.sum_add_distrib]

lemma actSO4_smul (Q : SO4) (c : ℝ) (u : E4) : actSO4 Q (c • u) = c • actSO4 Q u := by
  ext i
  simp only [actSO4_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

lemma actSO4_neg (Q : SO4) (u : E4) : actSO4 Q (-u) = -actSO4 Q u := by
  simpa using actSO4_smul Q (-1) u

lemma actSO4_inner (Q : SO4) (u v : E4) : inner ℝ (actSO4 Q u) (actSO4 Q v) = inner ℝ u v := by
  have hQ : Q.1ᵀ * Q.1 = 1 := by
    have hmem : Q.1 ∈ Matrix.orthogonalGroup (Fin 4) ℝ :=
      (Matrix.mem_specialOrthogonalGroup_iff.mp Q.2).1
    have h := Matrix.mem_unitaryGroup_iff'.mp hmem
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hdot : dotProduct (Q.1.mulVec (EuclideanSpace.equiv (Fin 4) ℝ u))
      (Q.1.mulVec (EuclideanSpace.equiv (Fin 4) ℝ v)) =
      dotProduct (EuclideanSpace.equiv (Fin 4) ℝ u) (EuclideanSpace.equiv (Fin 4) ℝ v) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hQ, Matrix.vecMul_one]
  simpa [actSO4, PiLp.inner_apply, dotProduct, mul_comm] using hdot

lemma actSO4_inner_inv (Q : SO4) (u v : E4) :
    inner ℝ (actSO4 Q u) v = inner ℝ u (actSO4 Q⁻¹ v) := by
  calc inner ℝ (actSO4 Q u) v = inner ℝ (actSO4 Q u) (actSO4 Q (actSO4 Q⁻¹ v)) := by
        rw [← actSO4_mul, mul_inv_cancel, actSO4_one]
    _ = inner ℝ u (actSO4 Q⁻¹ v) := actSO4_inner Q u _

lemma actSO4_norm (Q : SO4) (u : E4) : ‖actSO4 Q u‖ = ‖u‖ := by
  have hsq : ‖actSO4 Q u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, actSO4_inner]
  nlinarith [norm_nonneg (actSO4 Q u), norm_nonneg u]

lemma sum_inner_actSO4_basis_sq (Q : SO4) (u : E4) :
    ∑ j : Fin 4, (inner ℝ (actSO4 Q (basis4 j)) u) ^ 2 = ‖u‖ ^ 2 := by
  have h : ∀ j : Fin 4, inner ℝ (actSO4 Q (basis4 j)) u = inner ℝ (basis4 j) (actSO4 Q⁻¹ u) :=
    fun j ↦ actSO4_inner_inv Q (basis4 j) u
  simp_rw [h]
  rw [sum_inner_basis4_sq, actSO4_norm]

/-- `Q ∈ SO(4)` as a `LinearIsometryEquiv ℝ E4 E4`. -/
def so4LinearIsometryEquiv (Q : SO4) : E4 ≃ₗᵢ[ℝ] E4 where
  toFun := actSO4 Q
  invFun := actSO4 Q⁻¹
  map_add' := actSO4_add Q
  map_smul' := actSO4_smul Q
  left_inv u := by rw [← actSO4_mul, inv_mul_cancel, actSO4_one]
  right_inv u := by rw [← actSO4_mul, mul_inv_cancel, actSO4_one]
  norm_map' := actSO4_norm Q

/-! ### Convex Body Basics and Boltyanski Illumination-to-Covering in `ℝ⁴` -/

/-- A compact convex body in `ℝ⁴` with nonempty interior. -/
def IsConvexBody4 (W : Set E4) : Prop :=
  IsCompact W ∧ Convex ℝ W ∧ (interior W).Nonempty

lemma IsConvexBody4.isClosed {W : Set E4} (hW : IsConvexBody4 W) : IsClosed W := hW.1.isClosed
lemma IsConvexBody4.nonempty {W : Set E4} (hW : IsConvexBody4 W) : W.Nonempty :=
  hW.2.2.mono interior_subset
lemma IsConvexBody4.frontier_eq {W : Set E4} (hW : IsConvexBody4 W) :
    frontier W = W \ interior W := by
  rw [frontier, hW.isClosed.closure_eq]

lemma convex_interior_segment {W : Set E4} (hW : Convex ℝ W)
    {p x : E4} (hp : p ∈ interior W) (hx : x ∈ W) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (1 - t) • x + t • p ∈ interior W := by
  by_cases ht1' : t = 1
  · subst ht1'; simpa using hp
  · have hmem : (1 - t) • x + t • p ∈ (fun z : E4 ↦ (1 - t) • x + t • z) '' interior W :=
      ⟨p, hp, rfl⟩
    have hopen : IsOpen ((fun z : E4 ↦ (1 - t) • x + t • z) '' interior W) := by
      let e : E4 ≃ₜ E4 :=
        (Homeomorph.smulOfNeZero t ht0.ne').trans (Homeomorph.addLeft ((1 - t) • x))
      exact e.isOpenMap _ isOpen_interior
    have hsub : (fun z : E4 ↦ (1 - t) • x + t • z) '' interior W ⊆ W := by
      rintro _ ⟨z, hz, rfl⟩
      exact hW hx (interior_subset hz) (sub_nonneg.mpr ht1) ht0.le (by ring)
    exact interior_maximal hsub hopen hmem

lemma convexBody_closure_interior {W : Set E4} (hW : IsConvexBody4 W) :
    closure (interior W) = W := by
  apply Subset.antisymm
  · exact closure_minimal interior_subset hW.isClosed
  · intro x hx
    obtain ⟨p, hp⟩ := hW.2.2
    rw [Metric.mem_closure_iff]
    intro ε hε
    by_cases hpx : p = x
    · subst hpx; exact ⟨p, hp, by simpa using hε⟩
    · have hdist_pos : 0 < dist p x := dist_pos.mpr hpx
      let t : ℝ := min (1 / 2) (ε / (2 * dist p x))
      have ht0 : 0 < t := lt_min (by norm_num) (div_pos hε (by linarith))
      have ht1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
      refine ⟨(1 - t) • x + t • p, convex_interior_segment hW.2.1 hp hx ht0 ht1, ?_⟩
      have hsub : x - ((1 - t) • x + t • p) = t • (x - p) := by
        rw [sub_smul, one_smul, smul_sub]; abel
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht0, ← dist_eq_norm, dist_comm]
      have htle : t ≤ ε / (2 * dist p x) := min_le_right _ _
      calc t * dist p x ≤ (ε / (2 * dist p x)) * dist p x :=
            mul_le_mul_of_nonneg_right htle hdist_pos.le
        _ = ε / 2 := by field_simp [hdist_pos.ne']
        _ < ε := half_lt_self hε

/-- Illumination of a boundary point `x ∈ ∂W` by a nonzero vector `d`. -/
def Illuminates (W : Set E4) (d x : E4) : Prop :=
  d ≠ 0 ∧ ∃ t : ℝ, 0 < t ∧ x + t • d ∈ interior W

/-- Illumination of `∂W` by `m` directions. -/
def IlluminatesBoundary (W : Set E4) {m : ℕ} (d : Fin m → E4) : Prop :=
  (∀ i, d i ≠ 0) ∧ ∀ x ∈ frontier W, ∃ i : Fin m, ∃ t : ℝ, 0 < t ∧ x + t • d i ∈ interior W

private lemma continuous_finset_inf' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.inf' hs (fun i ↦ f i x)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    have hcont_a := hf a (Finset.mem_cons_self a s)
    have hcont_s := ih fun i hi ↦ hf i (Finset.mem_cons.mpr (Or.inr hi))
    have heq : (fun x ↦ (s.cons a ha).inf' (Finset.cons_nonempty ha) (fun i ↦ f i x)) =
        fun x ↦ min (f a x) (s.inf' hs (fun i ↦ f i x)) := by
      ext x; rw [Finset.inf'_cons]
    rw [heq]; exact hcont_a.min hcont_s

/-- **Boltyanski's Theorem (Illumination ⇒ Uniform Homothetic Covering)** in `ℝ⁴`. -/
theorem covering_of_illuminatesBoundary {W : Set E4} (hW : IsConvexBody4 W)
    {m : ℕ} (hm : 0 < m) {u : Fin m → E4} (hillum : IlluminatesBoundary W u) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ v : Fin m → E4,
      W ⊆ ⋃ i : Fin m, (fun x ↦ r • x + v i) '' W := by
  let U : ℕ → Set E4 := fun k ↦
    ⋃ i : Fin m, (fun x : E4 ↦ x + ((1 : ℝ) / ((k : ℝ) + 1)) • u i) ⁻¹' interior W
  have hU_open : ∀ k : ℕ, IsOpen (U k) := fun k ↦
    isOpen_iUnion fun i ↦ isOpen_interior.preimage (continuous_id.add continuous_const)
  have hU_mono : ∀ {k N : ℕ}, k ≤ N → ∀ {x : E4}, x ∈ W → x ∈ U k → x ∈ U N := by
    intro k N hkN x hxW hxU
    simp only [U, mem_iUnion, mem_preimage] at hxU ⊢
    obtain ⟨i, hi⟩ := hxU
    refine ⟨i, ?_⟩
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    let θ : ℝ := ((k : ℝ) + 1) / ((N : ℝ) + 1)
    have hθ0 : 0 < θ := div_pos hk_pos hN_pos
    have hθ1 : θ ≤ 1 := by rw [div_le_one hN_pos]; exact_mod_cast Nat.add_le_add_right hkN 1
    have hcombo : (1 - θ) • x + θ • (x + ((1 : ℝ) / ((k : ℝ) + 1)) • u i) =
        x + ((1 : ℝ) / ((N : ℝ) + 1)) • u i := by
      rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, smul_smul]
      congr 2; dsimp only [θ]; field_simp [hk_pos.ne', hN_pos.ne']
    rw [← hcombo]
    exact convex_interior_segment hW.2.1 hi hxW hθ0 hθ1
  have hcover : W ⊆ ⋃ k : ℕ, U k := by
    intro x hxW
    rw [mem_iUnion]
    by_cases hxint : x ∈ interior W
    · let i₀ : Fin m := ⟨0, hm⟩
      obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hxint)
      obtain ⟨k, hk⟩ := exists_nat_gt (‖u i₀‖ / ρ)
      refine ⟨k, ?_⟩
      simp only [U, mem_iUnion, mem_preimage]
      refine ⟨i₀, ?_⟩
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hdist : dist (x + ((1 : ℝ) / ((k : ℝ) + 1)) • u i₀) x < ρ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos one_pos hk_pos), one_div]
        have hlt : ‖u i₀‖ / ρ < (k : ℝ) + 1 := hk.trans (lt_add_one _)
        have hmul : ‖u i₀‖ < ((k : ℝ) + 1) * ρ := (div_lt_iff₀ hρ).mp hlt
        rw [inv_mul_lt_iff₀ hk_pos]; linarith
      exact interior_maximal hball isOpen_ball (Metric.mem_ball.mpr hdist)
    · have hxfr : x ∈ frontier W := by rw [hW.frontier_eq]; exact ⟨hxW, hxint⟩
      obtain ⟨i, t, ht, hxt⟩ := hillum.2 x hxfr
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / t)
      refine ⟨k, ?_⟩
      simp only [U, mem_iUnion, mem_preimage]
      refine ⟨i, ?_⟩
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hs_lt_t : (1 : ℝ) / ((k : ℝ) + 1) < t := by
        have h1 : 1 / t < (k : ℝ) + 1 := hk.trans (lt_add_one _)
        have h2 : 1 < ((k : ℝ) + 1) * t := (div_lt_iff₀ ht).mp h1
        rw [div_lt_iff₀ hk_pos]; linarith
      let θ : ℝ := ((1 : ℝ) / ((k : ℝ) + 1)) / t
      have hθ0 : 0 < θ := div_pos (div_pos one_pos hk_pos) ht
      have hθ1 : θ ≤ 1 := (div_le_one ht).mpr hs_lt_t.le
      have hcombo : (1 - θ) • x + θ • (x + t • u i) =
          x + ((1 : ℝ) / ((k : ℝ) + 1)) • u i := by
        rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, smul_smul]
        congr 2; dsimp only [θ]; field_simp [ht.ne', hk_pos.ne']
      rw [← hcombo]
      exact convex_interior_segment hW.2.1 hxt hxW hθ0 hθ1
  obtain ⟨s, hs⟩ := hW.1.elim_finite_subcover U hU_open hcover
  let N : ℕ := s.sup id
  let w : Fin m → E4 := fun i ↦ -(((1 : ℝ) / ((N : ℝ) + 1)) • u i)
  have hcov : W ⊆ ⋃ i : Fin m, (fun x ↦ x + w i) '' interior W := by
    intro x hxW
    have hx_union := hs hxW
    simp only [mem_iUnion, exists_prop] at hx_union
    obtain ⟨k, hks, hxk⟩ := hx_union
    have hxN : x ∈ U N := hU_mono (Finset.le_sup (f := id) hks) hxW hxk
    simp only [U, mem_iUnion, mem_preimage] at hxN
    obtain ⟨i, hi⟩ := hxN
    rw [mem_iUnion]
    refine ⟨i, x + ((1 : ℝ) / ((N : ℝ) + 1)) • u i, hi, ?_⟩
    dsimp only [w]; abel
  obtain ⟨p₀, hp₀⟩ := hW.2.2
  let T : E4 ≃ₜ E4 := Homeomorph.addRight (-p₀)
  let W₀ : Set E4 := T '' W
  have hW₀_comp : IsCompact W₀ := hW.1.image T.continuous
  have hW₀_conv : Convex ℝ W₀ := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    refine ⟨a • x + b • y, hW.2.1 hx hy ha hb hab, ?_⟩
    change a • x + b • y + -p₀ = a • (x + -p₀) + b • (y + -p₀)
    rw [smul_add, smul_add]
    have hp : -p₀ = a • (-p₀) + b • (-p₀) := by rw [← add_smul, hab, one_smul]
    conv_lhs => rw [hp]
    abel
  have hW₀_int : interior W₀ = T '' interior W := (T.image_interior W).symm
  have h0_int : (0 : E4) ∈ interior W₀ := by
    rw [hW₀_int]; exact ⟨p₀, hp₀, by simp [T]⟩
  have hne_fin : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let f : E4 → ℝ := fun y ↦
    (Finset.univ : Finset (Fin m)).inf' hne_fin (fun i ↦ gauge W₀ (y - w i))
  have hf_cont : Continuous f :=
    continuous_finset_inf' Finset.univ hne_fin _ fun i _ ↦
      (continuous_gauge hW₀_conv (mem_interior_iff_mem_nhds.mp h0_int)).comp
        (continuous_id.sub continuous_const)
  have hf_lt_one : ∀ y ∈ W₀, f y < 1 := by
    rintro y ⟨x, hxW, rfl⟩
    have hx_cov := hcov hxW
    rw [mem_iUnion] at hx_cov
    obtain ⟨i, z, hz_int, hzx⟩ := hx_cov
    have hmem : T x - w i ∈ interior W₀ := by
      rw [hW₀_int]
      refine ⟨z, hz_int, ?_⟩
      change z + -p₀ = (x + -p₀) - w i
      dsimp only at hzx; rw [← hzx]; abel
    have hlt : gauge W₀ (T x - w i) < 1 :=
      (gauge_lt_one_iff_mem_interior hW₀_conv (mem_interior_iff_mem_nhds.mp h0_int)).mpr hmem
    exact lt_of_le_of_lt (Finset.inf'_le (f := fun j ↦ gauge W₀ (T x - w j)) (Finset.mem_univ i)) hlt
  obtain ⟨y_max, hy_max_mem, hy_max⟩ :=
    hW₀_comp.exists_isMaxOn (hW.nonempty.image T) hf_cont.continuousOn
  let r : ℝ := max (1 / 2) (f y_max)
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hr1 : r < 1 := max_lt (by norm_num) (hf_lt_one y_max hy_max_mem)
  refine ⟨r, hr0, hr1, fun i ↦ w i + (1 - r) • p₀, ?_⟩
  intro x hxW
  have hyW₀ : T x ∈ W₀ := mem_image_of_mem T hxW
  have hfle : f (T x) ≤ r := (hy_max hyW₀).trans (le_max_right _ _)
  obtain ⟨i, _, hi_eq⟩ := Finset.exists_mem_eq_inf' hne_fin (fun j ↦ gauge W₀ (T x - w j))
  have hgi : gauge W₀ (T x - w i) ≤ r := by
    change f (T x) = gauge W₀ (T x - w i) at hi_eq; linarith
  have hscaled : r⁻¹ • (T x - w i) ∈ W₀ := by
    have hmem_cl := (gauge_le_one_iff_mem_closure hW₀_conv (mem_interior_iff_mem_nhds.mp h0_int)
      (x := r⁻¹ • (T x - w i))).mp (by
        rw [gauge_smul_of_nonneg (inv_nonneg.mpr hr0.le), smul_eq_mul]
        calc r⁻¹ * gauge W₀ (T x - w i) ≤ r⁻¹ * r :=
              mul_le_mul_of_nonneg_left hgi (inv_nonneg.mpr hr0.le)
          _ = 1 := inv_mul_cancel₀ hr0.ne')
    rwa [hW₀_comp.isClosed.closure_eq] at hmem_cl
  obtain ⟨z, hzW, hzeq⟩ := hscaled
  rw [mem_iUnion]
  refine ⟨i, z, hzW, ?_⟩
  have hz1 : r • (z + -p₀) = (x + -p₀) - w i := by
    have h' : r • T z = r • (r⁻¹ • (T x - w i)) := congrArg (r • ·) hzeq
    rw [smul_smul, mul_inv_cancel₀ hr0.ne', one_smul] at h'
    exact h'
  rw [smul_add, smul_neg] at hz1
  rw [sub_smul, one_smul]
  calc r • z + (w i + (p₀ - r • p₀)) = (r • z + -(r • p₀)) + w i + p₀ := by abel
    _ = ((x + -p₀) - w i) + w i + p₀ := by rw [hz1]
    _ = x := by abel

/-! ### Unconditional Sharp X-Ray Lower Bound (`X(W) ≥ 4`) -/

/-- Any three vectors in `ℝ⁴` admit a nonzero orthogonal vector `u ∈ ℝ⁴`. -/
lemma exists_nonzero_orth_three (d : Fin 3 → E4) :
    ∃ u : E4, u ≠ 0 ∧ ∀ i : Fin 3, inner ℝ u (d i) = 0 := by
  let S : Submodule ℝ E4 := Submodule.span ℝ (Set.range d)
  have hS_ne : S ≠ ⊤ := by
    intro htop
    have h1 : Module.finrank ℝ S ≤ 3 := by
      have hle := finrank_span_le_card (R := ℝ) (Set.range d)
      have hcard : (Set.range d).toFinset.card ≤ 3 := by
        have heq : (Set.range d).toFinset = Finset.univ.image d := by ext x; simp
        rw [heq]
        exact Finset.card_image_le.trans (by simp)
      exact hle.trans hcard
    have h2 : Module.finrank ℝ S = 4 := by
      rw [htop, finrank_top, finrank_euclideanSpace_fin]
    omega
  have hS_orth : (Sᗮ : Submodule ℝ E4) ≠ ⊥ := by
    intro hbot
    apply hS_ne
    have hsup := Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := S)
    rw [hbot, sup_bot_eq] at hsup
    exact hsup
  obtain ⟨u, huS, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS_orth
  refine ⟨u, hu0, fun i ↦ ?_⟩
  have hdi : d i ∈ S := Submodule.subset_span (Set.mem_range_self i)
  rw [real_inner_comm]
  exact Submodule.inner_right_of_mem_orthogonal hdi huS

/-- **Unconditional X-Ray Lower Bound (`X(W) ≥ 4`)**:
No three directions can X-ray every boundary point of a compact convex body `W ⊂ ℝ⁴`. -/
theorem lower_bound_xray {W : Set E4} (hW : IsConvexBody4 W) (d : Fin 3 → E4) :
    ¬ (∀ x ∈ frontier W, ∃ i : Fin 3, ∃ t : ℝ, x + t • d i ∈ interior W) := by
  intro hxray
  obtain ⟨u, hu, horth⟩ := exists_nonzero_orth_three d
  obtain ⟨x, hxW, hxmax⟩ := hW.1.exists_isMaxOn hW.nonempty
    (continuous_const.inner continuous_id : Continuous fun z : E4 ↦ inner ℝ u z).continuousOn
  have hx_not_int : x ∉ interior W := by
    intro hxint
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hxint)
    have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
    let z : E4 := x + (r / (2 * ‖u‖)) • u
    have hzW : z ∈ W := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      have : r / (2 * ‖u‖) * ‖u‖ = r / 2 := by field_simp [hun.ne']
      linarith
    have hle : inner ℝ u z ≤ inner ℝ u x := hxmax hzW
    dsimp only [z] at hle
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hle
    have hpos : 0 < r / (2 * ‖u‖) * ‖u‖ ^ 2 := by positivity
    linarith
  have hxfr : x ∈ frontier W := by rw [hW.frontier_eq]; exact ⟨hxW, hx_not_int⟩
  obtain ⟨i, t, hxt_int⟩ := hxray x hxfr
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hxt_int)
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let z : E4 := (x + t • d i) + (r / (2 * ‖u‖)) • u
  have hzW : z ∈ W := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    have : r / (2 * ‖u‖) * ‖u‖ = r / 2 := by field_simp [hun.ne']
    linarith
  have hle : inner ℝ u z ≤ inner ℝ u x := hxmax hzW
  dsimp only [z] at hle
  rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    horth i, mul_zero, add_zero, real_inner_self_eq_norm_sq] at hle
  have hpos : 0 < r / (2 * ‖u‖) * ‖u‖ ^ 2 := by positivity
  linarith

/-! ### Support Function, Normal Cone, and Constant-Width Geometry in `ℝ⁴` -/

/-- Support function `h_W(u) = sup_{x ∈ W} ⟨u, x⟩`. -/
def supportFun (W : Set E4) (u : E4) : ℝ :=
  sSup ((fun x ↦ inner ℝ u x) '' W)

/-- Unit outer normal cone `N_W(x) = {u ∈ S³ : ∀ z ∈ W, ⟨u, z⟩ ≤ ⟨u, x⟩}`. -/
def normalCone (W : Set E4) (x : E4) : Set E4 :=
  {u : E4 | ‖u‖ = 1 ∧ ∀ z ∈ W, inner ℝ u z ≤ inner ℝ u x}

/-- Constant width `d > 0` for a nonempty compact convex set `W ⊂ ℝ⁴`. -/
def IsConstantWidth4 (W : Set E4) (d : ℝ) : Prop :=
  0 < d ∧ IsCompact W ∧ Convex ℝ W ∧ W.Nonempty ∧
    ∀ u : E4, ‖u‖ = 1 → supportFun W u + supportFun W (-u) = d

lemma exists_support_point {W : Set E4} (hcomp : IsCompact W) (hne : W.Nonempty) (u : E4) :
    ∃ x ∈ W, inner ℝ u x = supportFun W u ∧ ∀ z ∈ W, inner ℝ u z ≤ inner ℝ u x := by
  obtain ⟨x, hxW, hxmax⟩ := hcomp.exists_isMaxOn hne
    (continuous_const.inner continuous_id : Continuous fun z : E4 ↦ inner ℝ u z).continuousOn
  have hgr : IsGreatest ((fun z ↦ inner ℝ u z) '' W) (inner ℝ u x) :=
    ⟨⟨x, hxW, rfl⟩, by rintro _ ⟨z, hz, rfl⟩; exact hxmax hz⟩
  exact ⟨x, hxW, hgr.csSup_eq.symm, fun z hz ↦ hxmax hz⟩

lemma inner_le_supportFun {W : Set E4} (hcomp : IsCompact W) (hne : W.Nonempty)
    {u x : E4} (hx : x ∈ W) : inner ℝ u x ≤ supportFun W u := by
  obtain ⟨y, _, hy_eq, hy_max⟩ := exists_support_point hcomp hne u
  rw [← hy_eq]; exact hy_max x hx

lemma supportFun_eq_iff {W : Set E4} (hcomp : IsCompact W) (hne : W.Nonempty)
    {u x : E4} (hx : x ∈ W) :
    inner ℝ u x = supportFun W u ↔ ∀ z ∈ W, inner ℝ u z ≤ inner ℝ u x := by
  constructor
  · intro h z hz; rw [h]; exact inner_le_supportFun hcomp hne hz
  · intro hmax
    have hgr : IsGreatest ((fun z ↦ inner ℝ u z) '' W) (inner ℝ u x) :=
      ⟨⟨x, hx, rfl⟩, by rintro _ ⟨z, hz, rfl⟩; exact hmax z hz⟩
    exact hgr.csSup_eq.symm

lemma constantWidth_interior_nonempty {W : Set E4} {d : ℝ} (hW : IsConstantWidth4 W d) :
    (interior W).Nonempty := by
  rcases hW with ⟨hd, hcomp, hconv, hne, hcw⟩
  by_contra hint
  rw [Set.not_nonempty_iff_eq_empty] at hint
  have hspan_ne : affineSpan ℝ W ≠ ⊤ := by
    intro htop
    have hne_int := hconv.interior_nonempty_iff_affineSpan_eq_top.mpr htop
    rw [hint] at hne_int
    exact hne_int.ne_empty rfl
  obtain ⟨x₀, hx₀⟩ := hne
  let V : Submodule ℝ E4 := vectorSpan ℝ W
  have hV_ne : V ≠ ⊤ := by
    intro hV
    apply hspan_ne
    rw [eq_top_iff]
    intro y _
    have hy : y - x₀ ∈ V := hV ▸ Submodule.mem_top
    have hsub : y - x₀ ∈ (affineSpan ℝ W).direction := by rwa [direction_affineSpan]
    have := AffineSubspace.vadd_mem_of_mem_direction hsub (subset_affineSpan ℝ W hx₀)
    simpa [vadd_eq_add, sub_add_cancel] using this
  have hV_orth : (Vᗮ : Submodule ℝ E4) ≠ ⊥ := by
    intro hbot
    apply hV_ne
    have hsup := Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := V)
    rw [hbot, sup_bot_eq] at hsup
    exact hsup
  obtain ⟨w, hwV, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV_orth
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  let u : E4 := ‖w‖⁻¹ • w
  have hu1 : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hwn, inv_mul_cancel₀ hwn.ne']
  have hconst : ∀ z ∈ W, inner ℝ u z = inner ℝ u x₀ := by
    intro z hz
    have hdiff : z - x₀ ∈ V := vsub_mem_vectorSpan ℝ hz hx₀
    have horth : inner ℝ w (z - x₀) = 0 := by
      rw [real_inner_comm]; exact Submodule.inner_right_of_mem_orthogonal hdiff hwV
    have : inner ℝ u (z - x₀) = 0 := by simp [u, real_inner_smul_left, horth]
    rw [inner_sub_right] at this; linarith
  have h1 : supportFun W u = inner ℝ u x₀ :=
    (supportFun_eq_iff hcomp ⟨x₀, hx₀⟩ hx₀).mpr (fun z hz ↦ (hconst z hz).le) |>.symm
  have h2 : supportFun W (-u) = -(inner ℝ u x₀) := by
    have heq : inner ℝ (-u) x₀ = -(inner ℝ u x₀) := inner_neg_left u x₀
    rw [← heq]
    exact (supportFun_eq_iff hcomp ⟨x₀, hx₀⟩ hx₀).mpr
      (fun z hz ↦ by rw [inner_neg_left, inner_neg_left, hconst z hz]) |>.symm
  linarith [hcw u hu1]

lemma IsConstantWidth4.isConvexBody {W : Set E4} {d : ℝ} (hW : IsConstantWidth4 W d) :
    IsConvexBody4 W :=
  ⟨hW.2.1, hW.2.2.1, constantWidth_interior_nonempty hW⟩

lemma cw2_diam_le_two {W : Set E4} (hW : IsConstantWidth4 W 2) {x y : E4}
    (hx : x ∈ W) (hy : y ∈ W) : ‖x - y‖ ≤ 2 := by
  by_cases hxy : x = y
  · subst hxy; simp
  · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    let v : E4 := ‖x - y‖⁻¹ • (x - y)
    have hv1 : ‖v‖ = 1 := by simp [v, norm_smul, hpos.ne']
    have hnorm : ‖x - y‖ = inner ℝ v x + inner ℝ (-v) y := by
      rw [inner_neg_left, ← sub_eq_add_neg, ← inner_sub_right]
      simp only [v, real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp [hpos.ne']
    have h1 := inner_le_supportFun hW.2.1 hW.2.2.2.1 (u := v) hx
    have h2 := inner_le_supportFun hW.2.1 hW.2.2.2.1 (u := -v) hy
    linarith [hW.2.2.2.2 v hv1]

lemma support_point_mem_frontier {W : Set E4} (hW : IsConvexBody4 W) {x u : E4}
    (hxW : x ∈ W) (hu : u ≠ 0) (hmax : ∀ z ∈ W, inner ℝ u z ≤ inner ℝ u x) :
    x ∈ frontier W := by
  rw [hW.frontier_eq]
  refine ⟨hxW, fun hxint ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hxint)
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let z : E4 := x + (r / (2 * ‖u‖)) • u
  have hzW : z ∈ W := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    have : r / (2 * ‖u‖) * ‖u‖ = r / 2 := by field_simp [hun.ne']
    linarith
  have hle := hmax z hzW
  dsimp only [z] at hle
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hle
  have hpos : 0 < r / (2 * ‖u‖) * ‖u‖ ^ 2 := by positivity
  linarith

lemma cw2_opposite_mem {W : Set E4} (hW : IsConstantWidth4 W 2) {x u : E4}
    (hx : x ∈ frontier W) (hu : u ∈ normalCone W x) :
    x - (2 : ℝ) • u ∈ frontier W ∧ -u ∈ normalCone W (x - (2 : ℝ) • u) := by
  have hxW : x ∈ W := by rw [hW.isConvexBody.frontier_eq] at hx; exact hx.1
  obtain ⟨y, hyW, hy_eq, hy_max⟩ := exists_support_point hW.2.1 hW.2.2.2.1 (-u)
  have hx_eq : inner ℝ u x = supportFun W u :=
    (supportFun_eq_iff hW.2.1 hW.2.2.2.1 hxW).mpr hu.2
  have hinner : inner ℝ u (x - y) = 2 := by
    rw [inner_sub_right, hx_eq]
    have hy' : -inner ℝ u y = supportFun W (-u) := by rwa [← inner_neg_left]
    linarith [hW.2.2.2.2 u hu.1]
  have hdist : ‖x - y‖ ≤ 2 := cw2_diam_le_two hW hxW hyW
  have hsq : ‖(x - y) - (2 : ℝ) • u‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      hu.1, real_inner_smul_right, real_inner_comm u (x - y), hinner]
    nlinarith [norm_nonneg (x - y)]
  have hnorm0 : ‖(x - y) - (2 : ℝ) • u‖ = 0 := by nlinarith [norm_nonneg ((x - y) - (2 : ℝ) • u)]
  have hyeq : y = x - (2 : ℝ) • u := by
    have h := sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
    calc y = x - (x - y) := by abel
      _ = x - (2 : ℝ) • u := by rw [h]
  subst hyeq
  have hnu : ‖-u‖ = 1 := by rw [norm_neg, hu.1]
  have hne : -u ≠ 0 := by intro h; rw [h, norm_zero] at hnu; norm_num at hnu
  exact ⟨support_point_mem_frontier hW.isConvexBody hyW hne hy_max, ⟨hnu, hy_max⟩⟩

lemma cw2_normal_unique {W : Set E4} (hW : IsConstantWidth4 W 2) {x x' u : E4}
    (hx : x ∈ frontier W) (hx' : x' ∈ frontier W)
    (hu : u ∈ normalCone W x) (hu' : u ∈ normalCone W x') : x = x' := by
  have hxW : x ∈ W := by rw [hW.isConvexBody.frontier_eq] at hx; exact hx.1
  have hx'W : x' ∈ W := by rw [hW.isConvexBody.frontier_eq] at hx'; exact hx'.1
  have hy := cw2_opposite_mem hW hx hu
  have hyW : x - (2 : ℝ) • u ∈ W := by rw [hW.isConvexBody.frontier_eq] at hy; exact hy.1.1
  have hinner : inner ℝ u (x' - (x - (2 : ℝ) • u)) = 2 := by
    have h1 : inner ℝ u x' = supportFun W u :=
      (supportFun_eq_iff hW.2.1 hW.2.2.2.1 hx'W).mpr hu'.2
    have h2 : inner ℝ (-u) (x - (2 : ℝ) • u) = supportFun W (-u) :=
      (supportFun_eq_iff hW.2.1 hW.2.2.2.1 hyW).mpr hy.2.2
    rw [inner_sub_right, h1]
    rw [inner_neg_left] at h2
    linarith [hW.2.2.2.2 u hu.1]
  have hdist : ‖x' - (x - (2 : ℝ) • u)‖ ≤ 2 := cw2_diam_le_two hW hx'W hyW
  have hsq : ‖(x' - (x - (2 : ℝ) • u)) - (2 : ℝ) • u‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      hu.1, real_inner_smul_right, real_inner_comm u _, hinner]
    nlinarith [norm_nonneg (x' - (x - (2 : ℝ) • u))]
  have h0 : (x' - (x - (2 : ℝ) • u)) - (2 : ℝ) • u = 0 :=
    norm_eq_zero.mp (by nlinarith [norm_nonneg ((x' - (x - (2 : ℝ) • u)) - (2 : ℝ) • u)])
  have : x' - x = 0 := by
    calc x' - x = (x' - (x - (2 : ℝ) • u)) - (2 : ℝ) • u := by abel
      _ = 0 := h0
  exact (sub_eq_zero.mp this).symm

lemma cw2_normal_cone_diam {W : Set E4} (hW : IsConstantWidth4 W 2) {x u₁ u₂ : E4}
    (hx : x ∈ frontier W) (hu₁ : u₁ ∈ normalCone W x) (hu₂ : u₂ ∈ normalCone W x) :
    (1 / 2 : ℝ) ≤ inner ℝ u₁ u₂ := by
  have hy₁ : x - (2 : ℝ) • u₁ ∈ W := by
    have := (cw2_opposite_mem hW hx hu₁).1; rw [hW.isConvexBody.frontier_eq] at this; exact this.1
  have hy₂ : x - (2 : ℝ) • u₂ ∈ W := by
    have := (cw2_opposite_mem hW hx hu₂).1; rw [hW.isConvexBody.frontier_eq] at this; exact this.1
  have hdist : ‖(x - (2 : ℝ) • u₁) - (x - (2 : ℝ) • u₂)‖ ≤ 2 := cw2_diam_le_two hW hy₁ hy₂
  have hsub : (x - (2 : ℝ) • u₁) - (x - (2 : ℝ) • u₂) = (2 : ℝ) • (u₂ - u₁) := by
    rw [smul_sub]; abel
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hdist
  have hu_dist : ‖u₂ - u₁‖ ≤ 1 := by linarith
  have hsq : ‖u₂ - u₁‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (u₂ - u₁)]
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu₁.1, hu₂.1, real_inner_comm u₁ u₂] at hsq
  linarith

lemma normalCone_nonempty {W : Set E4} (hW : IsConvexBody4 W) {x : E4} (hx : x ∈ frontier W) :
    (normalCone W x).Nonempty := by
  have hx_not_int : x ∉ interior W := by rw [hW.frontier_eq] at hx; exact hx.2
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hW.2.1.interior isOpen_interior hx_not_int
  let v : E4 := (InnerProductSpace.toDual ℝ E4).symm f
  have hv : ∀ z : E4, inner ℝ v z = f z := fun z ↦ by simp [v]
  have hv_ne : v ≠ 0 := by
    intro h0
    obtain ⟨p, hp⟩ := hW.2.2
    have hlt := hf p hp
    rw [← hv p, ← hv x, h0, inner_zero_left, inner_zero_left] at hlt
    exact lt_irrefl 0 hlt
  have hle_W : ∀ z ∈ W, inner ℝ v z ≤ inner ℝ v x := by
    intro z hz
    rw [← convexBody_closure_interior hW] at hz
    have hle_int : ∀ w ∈ interior W, inner ℝ v w ≤ inner ℝ v x := fun w hw ↦ by
      rw [hv w, hv x]; exact (hf w hw).le
    exact le_on_closure hle_int (continuous_const.inner continuous_id).continuousOn continuousOn_const hz
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  refine ⟨‖v‖⁻¹ • v, ?_, fun z hz ↦ ?_⟩
  · simp [norm_smul, hvn.ne']
  · rw [real_inner_smul_left, real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (hle_W z hz) (inv_nonneg.mpr hvn.le)

lemma normalCone_isCompact {W : Set E4} (x : E4) : IsCompact (normalCone W x) := by
  have hsub : normalCone W x ⊆ Metric.sphere (0 : E4) 1 := fun u hu ↦ by
    rw [Metric.mem_sphere, dist_zero_right]; exact hu.1
  have hclosed : IsClosed (normalCone W x) := by
    have heq : normalCone W x =
        Metric.sphere (0 : E4) 1 ∩ ⋂ z ∈ W, {u : E4 | inner ℝ u z ≤ inner ℝ u x} := by
      ext u; simp [normalCone]
    rw [heq]
    exact isClosed_sphere.inter (isClosed_biInter fun z _ ↦
      isClosed_le (continuous_id.inner continuous_const) (continuous_id.inner continuous_const))
  exact (isCompact_sphere (0 : E4) 1).of_isClosed_subset hclosed hsub

lemma normalCone_sconv {W : Set E4} (hW : IsConstantWidth4 W 2) {x : E4} (hx : x ∈ frontier W) :
    ∀ u ∈ normalCone W x, ∀ v ∈ normalCone W x, ∀ a b : ℝ, 0 < a → 0 < b →
      ‖a • u + b • v‖⁻¹ • (a • u + b • v) ∈ normalCone W x := by
  intro u hu v hv a b ha hb
  have huv : (1 / 2 : ℝ) ≤ inner ℝ u v := cw2_normal_cone_diam hW hx hu hv
  have hsq : 0 < ‖a • u + b • v‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos ha, abs_of_pos hb, hu.1, hv.1, real_inner_smul_left, real_inner_smul_right]
    nlinarith [mul_pos ha hb]
  have hpos : 0 < ‖a • u + b • v‖ := by nlinarith [norm_nonneg (a • u + b • v)]
  refine ⟨?_, fun z hz ↦ ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
  · rw [real_inner_smul_left, real_inner_smul_left, inner_add_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (hu.2 z hz) ha.le)
        (mul_le_mul_of_nonneg_left (hv.2 z hz) hb.le))
      (inv_nonneg.mpr hpos.le)

/-- **Dual Illumination Criterion on `S³`**:
A nonzero vector `d ∈ ℝ⁴` illuminates `x ∈ ∂W` iff `⟨d, u⟩ < 0` for all `u ∈ N_W(x)`. -/
theorem illuminates_iff_normalCone {W : Set E4} (hW : IsConvexBody4 W)
    {x d : E4} (hx : x ∈ frontier W) (hd : d ≠ 0) :
    Illuminates W d x ↔ ∀ u ∈ normalCone W x, inner ℝ d u < 0 := by
  have hxW : x ∈ W := by rw [hW.frontier_eq] at hx; exact hx.1
  constructor
  · rintro ⟨_, t, ht, hxt⟩ u hu
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hxt)
    let z : E4 := (x + t • d) + (r / 2) • u
    have hzW : z ∈ W := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by linarith), hu.1]
      linarith
    have hle := hu.2 z hzW
    dsimp only [z] at hle
    rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu.1, real_inner_comm d u] at hle
    nlinarith
  · intro hneg
    refine ⟨hd, ?_⟩
    by_contra hno
    push Not at hno
    have hex_u : ∀ k : ℕ, ∃ u : E4, ‖u‖ = 1 ∧
        ∀ z ∈ W, inner ℝ u z ≤ inner ℝ u (x + ((1 : ℝ) / ((k : ℝ) + 1)) • d) := by
      intro k
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      let p : E4 := x + ((1 : ℝ) / ((k : ℝ) + 1)) • d
      have hp_not_int : p ∉ interior W := hno _ hpos
      obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hW.2.1.interior isOpen_interior hp_not_int
      let v : E4 := (InnerProductSpace.toDual ℝ E4).symm f
      have hv : ∀ z : E4, inner ℝ v z = f z := fun z ↦ by simp [v]
      have hv_ne : v ≠ 0 := by
        intro h0
        obtain ⟨q, hq⟩ := hW.2.2
        have hlt := hf q hq
        rw [← hv q, ← hv p, h0, inner_zero_left, inner_zero_left] at hlt
        exact lt_irrefl 0 hlt
      have hle_W : ∀ z ∈ W, inner ℝ v z ≤ inner ℝ v p := by
        intro z hz
        rw [← convexBody_closure_interior hW] at hz
        have hle_int : ∀ w ∈ interior W, inner ℝ v w ≤ inner ℝ v p := fun w hw ↦ by
          rw [hv w, hv p]; exact (hf w hw).le
        exact le_on_closure hle_int (continuous_const.inner continuous_id).continuousOn
          continuousOn_const hz
      have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      refine ⟨‖v‖⁻¹ • v, by simp [norm_smul, hvn.ne'], fun z hz ↦ ?_⟩
      rw [real_inner_smul_left, real_inner_smul_left]
      exact mul_le_mul_of_nonneg_left (hle_W z hz) (inv_nonneg.mpr hvn.le)
    choose u hu_norm hu_le using hex_u
    have hu_sph : ∀ k, u k ∈ Metric.sphere (0 : E4) 1 := fun k ↦ by
      rw [Metric.mem_sphere, dist_zero_right]; exact hu_norm k
    obtain ⟨u₀, hu₀_sph, φ, hφ_strict, hu_lim⟩ :=
      (isCompact_sphere (0 : E4) 1).tendsto_subseq hu_sph
    have hε_lim : Tendsto (fun k : ℕ ↦ ((1 : ℝ) / ((φ k : ℝ) + 1))) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_strict.tendsto_atTop
    have hp_lim : Tendsto (fun k : ℕ ↦ x + ((1 : ℝ) / ((φ k : ℝ) + 1)) • d) atTop (𝓝 x) := by
      simpa using tendsto_const_nhds.add (hε_lim.smul_const d)
    have hu₀_cone : u₀ ∈ normalCone W x := by
      refine ⟨by rw [Metric.mem_sphere, dist_zero_right] at hu₀_sph; exact hu₀_sph, fun z hz ↦ ?_⟩
      exact le_of_tendsto_of_tendsto (hu_lim.inner tendsto_const_nhds) (hu_lim.inner hp_lim)
        (Eventually.of_forall fun k ↦ hu_le (φ k) z hz)
    have hnonneg_k : ∀ k : ℕ, 0 ≤ inner ℝ d (u (φ k)) := by
      intro k
      have h1 := hu_le (φ k) x hxW
      rw [inner_add_right, real_inner_smul_right, real_inner_comm d (u (φ k))] at h1
      have hpos : (0 : ℝ) < 1 / ((φ k : ℝ) + 1) := by positivity
      nlinarith
    have hnonneg : 0 ≤ inner ℝ d u₀ :=
      ge_of_tendsto (tendsto_const_nhds.inner hu_lim) (Eventually.of_forall hnonneg_k)
    linarith [hneg u₀ hu₀_cone]

/-- **X-Ray / Antipodal-Illumination Equivalence for Constant-Width Bodies**:
For `q ≠ 0` and `x ∈ ∂W`, if `q^⊥ ∩ N_W(x) = ∅`, then EITHER `+q` OR `-q` illuminates `x`
(and hence the line `ℝ • q` X-rays `x`). -/
lemma xray_and_illum_of_disjoint_normalCone {W : Set E4} (hW : IsConstantWidth4 W 2)
    {x q : E4} (hx : x ∈ frontier W) (hq : q ≠ 0)
    (hdisj : ∀ u ∈ normalCone W x, inner ℝ q u ≠ 0) :
    (Illuminates W q x ∨ Illuminates W (-q) x) ∧ (∃ t : ℝ, x + t • q ∈ interior W) := by
  obtain ⟨u₀, hu₀⟩ := normalCone_nonempty hW.isConvexBody hx
  have hsconv := normalCone_sconv hW hx
  by_cases hpos : 0 < inner ℝ q u₀
  · have hall_pos : ∀ u ∈ normalCone W x, 0 < inner ℝ q u := by
      intro u hu
      by_contra hle
      push Not at hle
      have hlt : inner ℝ q u < 0 := lt_of_le_of_ne hle (hdisj u hu)
      let a : ℝ := -inner ℝ q u
      let b : ℝ := inner ℝ q u₀
      have ha : 0 < a := by linarith
      have hb : 0 < b := hpos
      have hmem := hsconv u₀ hu₀ u hu a b ha hb
      have hzero : inner ℝ q (‖a • u₀ + b • u‖⁻¹ • (a • u₀ + b • u)) = 0 := by
        rw [real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
        dsimp only [a, b]; ring
      exact hdisj _ hmem hzero
    have hill : Illuminates W (-q) x := by
      rw [illuminates_iff_normalCone hW.isConvexBody hx (neg_ne_zero.mpr hq)]
      intro u hu
      rw [inner_neg_left]; linarith [hall_pos u hu]
    rcases hill with ⟨_, t, ht, hxt⟩
    refine ⟨Or.inr ⟨neg_ne_zero.mpr hq, t, ht, hxt⟩, ⟨-t, ?_⟩⟩
    rwa [neg_smul, ← smul_neg]
  · have hlt₀ : inner ℝ q u₀ < 0 := lt_of_le_of_ne (le_of_not_gt hpos) (hdisj u₀ hu₀)
    have hall_neg : ∀ u ∈ normalCone W x, inner ℝ q u < 0 := by
      intro u hu
      by_contra hge
      push Not at hge
      have hgt : 0 < inner ℝ q u := lt_of_le_of_ne hge (Ne.symm (hdisj u hu))
      let a : ℝ := inner ℝ q u
      let b : ℝ := -inner ℝ q u₀
      have ha : 0 < a := hgt
      have hb : 0 < b := by linarith
      have hmem := hsconv u₀ hu₀ u hu a b ha hb
      have hzero : inner ℝ q (‖a • u₀ + b • u‖⁻¹ • (a • u₀ + b • u)) = 0 := by
        rw [real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
        dsimp only [a, b]; ring
      exact hdisj _ hmem hzero
    have hill : Illuminates W q x :=
      (illuminates_iff_normalCone hW.isConvexBody hx hq).mpr hall_neg
    rcases hill with ⟨_, t, ht, hxt⟩
    exact ⟨Or.inl ⟨hq, t, ht, hxt⟩, ⟨t, hxt⟩⟩

/-- Scaling a constant-width `d` body in `ℝ⁴` to constant width `2`. -/
lemma cw_scale_to_two {W : Set E4} {d : ℝ} (hW : IsConstantWidth4 W d) :
    IsConstantWidth4 ((fun x : E4 ↦ (2 / d) • x) '' W) 2 := by
  rcases hW with ⟨hd, hcomp, hconv, hne, hcw⟩
  have hc : 0 < 2 / d := div_pos (by norm_num) hd
  have hcont : Continuous (fun x : E4 ↦ (2 / d) • x) := continuous_const_smul (2 / d)
  refine ⟨by norm_num, hcomp.image hcont, ?_, hne.image _, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    refine ⟨a • x + b • y, hconv hx hy ha hb hab, ?_⟩
    dsimp only; rw [smul_add, smul_comm (2 / d) a, smul_comm (2 / d) b]
  · intro u hu
    have hsup : ∀ v : E4, supportFun ((fun x : E4 ↦ (2 / d) • x) '' W) v =
        (2 / d) * supportFun W v := by
      intro v
      obtain ⟨x, hxW, hx_eq, hx_max⟩ := exists_support_point hcomp hne v
      have hmem : (2 / d) • x ∈ (fun z : E4 ↦ (2 / d) • z) '' W := ⟨x, hxW, rfl⟩
      have hmax' : ∀ w ∈ (fun z : E4 ↦ (2 / d) • z) '' W,
          inner ℝ v w ≤ inner ℝ v ((2 / d) • x) := by
        rintro _ ⟨z, hz, rfl⟩
        rw [real_inner_smul_right, real_inner_smul_right]
        exact mul_le_mul_of_nonneg_left (hx_max z hz) hc.le
      have heq := (supportFun_eq_iff (hcomp.image hcont) (hne.image _) hmem).mpr hmax'
      rw [← heq, real_inner_smul_right, hx_eq]
    rw [hsup u, hsup (-u), ← mul_add, hcw u hu]
    field_simp [hd.ne']

lemma normalCone_scale {W : Set E4} {c : ℝ} (hc : 0 < c) {x : E4} :
    normalCone ((fun z : E4 ↦ c • z) '' W) (c • x) = normalCone W x := by
  ext u
  simp only [normalCone, mem_ofPred_eq, mem_image]
  constructor
  · rintro ⟨hu1, hmax⟩
    refine ⟨hu1, fun z hz ↦ ?_⟩
    have := hmax (c • z) ⟨z, hz, rfl⟩
    rw [real_inner_smul_right, real_inner_smul_right] at this
    exact le_of_mul_le_mul_left this hc
  · rintro ⟨hu1, hmax⟩
    refine ⟨hu1, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    rw [real_inner_smul_right, real_inner_smul_right]
    exact mul_le_mul_of_nonneg_left (hmax z hz) hc.le

end

end ConstantWidth4D
