import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.HahnBanach

open Set Metric Filter
open scoped Topology Pointwise

namespace HadwigerNd

noncomputable section

/-- `n`-dimensional Euclidean space `ℝⁿ`. -/
abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Construct a vector in `Rn n` from its coordinate function `Fin n → ℝ`. -/
def ofCoords {n : ℕ} (f : Fin n → ℝ) : Rn n :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm f

@[simp] lemma ofCoords_apply {n : ℕ} (f : Fin n → ℝ) (i : Fin n) :
    ofCoords f i = f i := rfl

/-- Standard Euclidean inner product as a coordinate sum. -/
lemma inner_eq_sum {n : ℕ} (u v : Rn n) :
    inner ℝ u v = ∑ i : Fin n, u i * v i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

/-- A convex body in `ℝⁿ`: compact, convex, with nonempty interior. -/
def IsConvexBody {n : ℕ} (K : Set (Rn n)) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

lemma IsConvexBody.isCompact {n : ℕ} {K : Set (Rn n)} (hK : IsConvexBody K) : IsCompact K := hK.1
lemma IsConvexBody.isClosed {n : ℕ} {K : Set (Rn n)} (hK : IsConvexBody K) : IsClosed K :=
  hK.1.isClosed
lemma IsConvexBody.convex {n : ℕ} {K : Set (Rn n)} (hK : IsConvexBody K) : Convex ℝ K := hK.2.1
lemma IsConvexBody.interior_nonempty {n : ℕ} {K : Set (Rn n)} (hK : IsConvexBody K) :
    (interior K).Nonempty := hK.2.2
lemma IsConvexBody.nonempty {n : ℕ} {K : Set (Rn n)} (hK : IsConvexBody K) : K.Nonempty :=
  hK.2.2.mono interior_subset
lemma IsConvexBody.convex_interior {n : ℕ} {K : Set (Rn n)} (hK : IsConvexBody K) :
    Convex ℝ (interior K) := hK.2.1.interior

/-- The standard unit `n`-cube `Q_n = [-1, 1]ⁿ`. -/
def unitCube (n : ℕ) : Set (Rn n) :=
  {x : Rn n | ∀ i : Fin n, |x i| ≤ 1}

/-- An affine parallelotope in `ℝⁿ`. -/
def IsParallelotope {n : ℕ} (K : Set (Rn n)) : Prop :=
  ∃ (A : Rn n ≃L[ℝ] Rn n) (b : Rn n), K = (fun x => A x + b) '' unitCube n

/-- Halved difference body `S = (1/2)(K - K)`. -/
def halvedDiff {n : ℕ} (K : Set (Rn n)) : Set (Rn n) :=
  {z : Rn n | ∃ x ∈ K, ∃ y ∈ K, z = (1 / 2 : ℝ) • (x - y)}

/-- Illumination of a boundary point `x ∈ ∂K` by a nonzero direction `u`. -/
def Illuminates {n : ℕ} (K : Set (Rn n)) (u x : Rn n) : Prop :=
  u ≠ 0 ∧ ∃ t : ℝ, 0 < t ∧ x + t • u ∈ interior K

/-- Boundary illumination of `K` by `m` directions. -/
def IlluminatesBoundary {n : ℕ} (K : Set (Rn n)) {m : ℕ} (u : Fin m → Rn n) : Prop :=
  ∀ x ∈ frontier K, ∃ i : Fin m, Illuminates K (u i) x

/-- Polar body `K° = {y ∈ ℝⁿ : ∀ x ∈ K, ⟨y, x⟩ ≤ 1}`. -/
def polarBody {n : ℕ} (K : Set (Rn n)) : Set (Rn n) :=
  {y : Rn n | ∀ x ∈ K, inner ℝ y x ≤ 1}

/-- Active dual face `F_x(K) = {y ∈ K° : ⟨y, x⟩ = 1}` at `x ∈ ∂K`. -/
def activeFace {n : ℕ} (K : Set (Rn n)) (x : Rn n) : Set (Rn n) :=
  {y : Rn n | y ∈ polarBody K ∧ inner ℝ y x = 1}

/-! ### Basic affine and topological properties of convex bodies -/

lemma convexBody_frontier_eq {n : ℕ} {K : Set (Rn n)} (hK : IsConvexBody K) :
    frontier K = K \ interior K := by
  rw [frontier, hK.isClosed.closure_eq]

lemma convex_interior_segment_of_mem {n : ℕ} {K : Set (Rn n)} (hK : Convex ℝ K)
    {p x : Rn n} (hp : p ∈ interior K) (hx : x ∈ K) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (1 - t) • x + t • p ∈ interior K := by
  by_cases ht1' : t = 1
  · subst ht1'; simpa using hp
  · have ht1_lt : t < 1 := lt_of_le_of_ne ht1 ht1'
    have hmem : (1 - t) • x + t • p ∈
        (fun z : Rn n => (1 - t) • x + t • z) '' interior K :=
      ⟨p, hp, rfl⟩
    have hopen : IsOpen ((fun z : Rn n => (1 - t) • x + t • z) '' interior K) := by
      let e : Rn n ≃ₜ Rn n :=
        (Homeomorph.smulOfNeZero t ht0.ne').trans (Homeomorph.addLeft ((1 - t) • x))
      exact e.isOpenMap _ isOpen_interior
    have hsub : (fun z : Rn n => (1 - t) • x + t • z) '' interior K ⊆ K := by
      rintro _ ⟨z, hz, rfl⟩
      exact hK hx (interior_subset hz) (sub_nonneg.mpr ht1) ht0.le (by ring)
    exact interior_maximal hsub hopen hmem

lemma convexBody_closure_interior {n : ℕ} {K : Set (Rn n)} (hK : IsConvexBody K) :
    closure (interior K) = K := by
  apply Subset.antisymm
  · exact closure_minimal interior_subset hK.isClosed
  · intro x hx
    obtain ⟨p, hp⟩ := hK.interior_nonempty
    rw [Metric.mem_closure_iff]
    intro ε hε
    by_cases hpx : p = x
    · subst hpx; exact ⟨p, hp, by simpa using hε⟩
    · have hdist_pos : 0 < dist p x := dist_pos.mpr hpx
      let t : ℝ := min (1 / 2) (ε / (2 * dist p x))
      have ht0 : 0 < t := lt_min (by norm_num) (div_pos hε (by linarith))
      have ht1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
      refine ⟨(1 - t) • x + t • p, convex_interior_segment_of_mem hK.convex hp hx ht0 ht1, ?_⟩
      have hsub : x - ((1 - t) • x + t • p) = t • (x - p) := by
        rw [sub_smul, one_smul, smul_sub]; abel
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht0, ← dist_eq_norm, dist_comm]
      have htle : t ≤ ε / (2 * dist p x) := min_le_right _ _
      calc t * dist p x ≤ (ε / (2 * dist p x)) * dist p x :=
            mul_le_mul_of_nonneg_right htle hdist_pos.le
        _ = ε / 2 := by field_simp [hdist_pos.ne']
        _ < ε := half_lt_self hε

lemma isConvexBody_image_affine {n : ℕ} {K : Set (Rn n)} (hK : IsConvexBody K)
    (A : Rn n ≃L[ℝ] Rn n) (b : Rn n) :
    IsConvexBody ((fun x => A x + b) '' K) := by
  let e : Rn n ≃ₜ Rn n := A.toHomeomorph.trans (Homeomorph.addRight b)
  have heq : (fun x => A x + b) '' K = e '' K := rfl
  refine ⟨hK.1.image e.continuous, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b' ha hb' hab
    refine ⟨a • x + b' • y, hK.2.1 hx hy ha hb' hab, ?_⟩
    dsimp only
    simp only [map_add, map_smul, smul_add]
    have hb_eq : b = a • b + b' • b := by rw [← add_smul, hab, one_smul]
    conv_lhs => rw [hb_eq]
    abel
  · rw [heq, ← e.image_interior]
    exact hK.2.2.image e

lemma isConvexBody_image_linearEquiv {n : ℕ} {K : Set (Rn n)} (hK : IsConvexBody K)
    (A : Rn n ≃L[ℝ] Rn n) :
    IsConvexBody (A '' K) := by
  simpa using isConvexBody_image_affine hK A 0

lemma frontier_image_affine {n : ℕ} {K : Set (Rn n)} (A : Rn n ≃L[ℝ] Rn n) (b : Rn n) :
    frontier ((fun z => A z + b) '' K) = (fun z => A z + b) '' frontier K := by
  let e : Rn n ≃ₜ Rn n := A.toHomeomorph.trans (Homeomorph.addRight b)
  exact (e.image_frontier K).symm

lemma isParallelotope_iff_image_affine {n : ℕ} {K : Set (Rn n)}
    (A : Rn n ≃L[ℝ] Rn n) (b : Rn n) :
    IsParallelotope ((fun x => A x + b) '' K) ↔ IsParallelotope K := by
  constructor
  · rintro ⟨B, c, hEq⟩
    refine ⟨B.trans A.symm, A.symm (c - b), ?_⟩
    ext x
    constructor
    · intro hx
      have hmem : A x + b ∈ (fun z => B z + c) '' unitCube n := hEq ▸ mem_image_of_mem _ hx
      rcases hmem with ⟨u, hu, hux⟩
      refine ⟨u, hu, ?_⟩
      change A.symm (B u) + A.symm (c - b) = x
      rw [← map_add]
      have : B u + (c - b) = A x := by
        have h1 : B u + c = A x + b := hux
        calc B u + (c - b) = (B u + c) - b := by abel
          _ = (A x + b) - b := by rw [h1]
          _ = A x := by abel
      rw [this, A.symm_apply_apply]
    · rintro ⟨u, hu, rfl⟩
      have hmem : B u + c ∈ (fun x => A x + b) '' K := hEq.symm ▸ mem_image_of_mem _ hu
      rcases hmem with ⟨y, hy, hyu⟩
      have heq : y = A.symm (B u) + A.symm (c - b) := by
        apply A.injective
        rw [map_add, A.apply_symm_apply, A.apply_symm_apply]
        have h1 : A y + b = B u + c := hyu
        calc A y = (A y + b) - b := by abel
          _ = (B u + c) - b := by rw [h1]
          _ = B u + (c - b) := by abel
      show A.symm (B u) + A.symm (c - b) ∈ K
      rwa [← heq]
  · rintro ⟨B, c, rfl⟩
    refine ⟨B.trans A, A c + b, ?_⟩
    ext y
    simp only [mem_image, ContinuousLinearEquiv.trans_apply]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨u, hu, by rw [map_add]; abel⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨B u + c, ⟨u, hu, rfl⟩, by rw [map_add]; abel⟩

lemma illuminates_image_affine_iff {n : ℕ} {K : Set (Rn n)}
    (A : Rn n ≃L[ℝ] Rn n) (b u x : Rn n) :
    Illuminates ((fun z => A z + b) '' K) (A u) (A x + b) ↔ Illuminates K u x := by
  let e : Rn n ≃ₜ Rn n := A.toHomeomorph.trans (Homeomorph.addRight b)
  have hint : interior ((fun z => A z + b) '' K) = (fun z => A z + b) '' interior K :=
    (e.image_interior K).symm
  constructor
  · rintro ⟨hAu, t, ht, hmem⟩
    refine ⟨fun hu => hAu (by rw [hu, map_zero]), t, ht, ?_⟩
    rw [hint] at hmem
    rcases hmem with ⟨z, hz, hzeq⟩
    have hz' : z = x + t • u := by
      apply A.injective
      have h1 : A z + b = A (x + t • u) + b := by
        rw [map_add, map_smul]; calc A z + b = A x + b + t • A u := hzeq
          _ = A x + t • A u + b := by abel
      exact add_right_cancel h1
    rwa [← hz']
  · rintro ⟨hu, t, ht, hmem⟩
    refine ⟨fun hAu => hu (A.injective (by rwa [map_zero])), t, ht, ?_⟩
    rw [hint]
    refine ⟨x + t • u, hmem, ?_⟩
    dsimp only
    rw [map_add, map_smul]; abel

lemma halvedDiff_image_linearEquiv {n : ℕ} (K : Set (Rn n)) (A : Rn n ≃L[ℝ] Rn n) :
    halvedDiff (A '' K) = A '' halvedDiff K := by
  ext z
  simp only [halvedDiff, mem_ofPred_eq, mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨(1 / 2 : ℝ) • (x - y), ⟨x, hx, y, hy, rfl⟩, ?_⟩
    rw [map_smul, map_sub]
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    refine ⟨A x, ⟨x, hx, rfl⟩, A y, ⟨y, hy, rfl⟩, ?_⟩
    rw [map_smul, map_sub]

lemma zero_mem_interior_of_smul_unitCube {n : ℕ} {K : Set (Rn n)} {c : ℝ} (hc : 0 < c)
    (h_in : (fun z : Rn n => c • z) '' unitCube n ⊆ K) :
    (0 : Rn n) ∈ interior K := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨c, hc, fun x hx => ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hx
  have hx_cube : c⁻¹ • x ∈ unitCube n := by
    intro i
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hc]
    have hi : |x i| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    rw [inv_mul_le_iff₀ hc, mul_one]
    exact hi.trans hx.le
  have hmem : c • (c⁻¹ • x) ∈ K := h_in ⟨c⁻¹ • x, hx_cube, rfl⟩
  simpa [smul_smul, mul_inv_cancel₀ hc.ne'] using hmem

/-! ### Polar duality characterization of illumination in `ℝⁿ` -/

lemma polarBody_isClosed {n : ℕ} (K : Set (Rn n)) : IsClosed (polarBody K) := by
  have heq : polarBody K = ⋂ x ∈ K, {y : Rn n | inner ℝ y x ≤ 1} := by
    ext y; simp [polarBody]
  rw [heq]
  exact isClosed_biInter fun x _ =>
    isClosed_le (continuous_id.inner continuous_const) continuous_const

lemma polarBody_isCompact {n : ℕ} {K : Set (Rn n)} (h0 : (0 : Rn n) ∈ interior K) :
    IsCompact (polarBody K) := by
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  have hsub : polarBody K ⊆ Metric.closedBall (0 : Rn n) (2 / r) := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hy0 : y = 0
    · rw [hy0, norm_zero]; positivity
    · have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      let x : Rn n := (r / (2 * ‖y‖)) • y
      have hxK : x ∈ K := by
        apply hball
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by positivity)]
        have : r / (2 * ‖y‖) * ‖y‖ = r / 2 := by field_simp [hyn.ne']
        linarith
      have hin := hy x hxK
      dsimp only [x] at hin
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at hin
      have h1 : r / (2 * ‖y‖) * ‖y‖ ^ 2 = r * ‖y‖ / 2 := by field_simp [hyn.ne']
      rw [h1] at hin
      rw [le_div_iff₀ hr_pos]
      linarith
  exact (isCompact_closedBall (0 : Rn n) (2 / r)).of_isClosed_subset (polarBody_isClosed K) hsub

/-- Exact polar characterization of illumination at a boundary point `x ∈ ∂K` in `ℝⁿ`. -/
theorem illuminates_iff_activeFace {n : ℕ} {K : Set (Rn n)}
    (hK : IsConvexBody K) (h0 : (0 : Rn n) ∈ interior K)
    {x : Rn n} (hx : x ∈ frontier K) {u : Rn n} (hu : u ≠ 0) :
    Illuminates K u x ↔ ∀ y ∈ activeFace K x, inner ℝ y u < 0 := by
  constructor
  · rintro ⟨_, t, ht, hxt⟩ y hy
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hxt)
    have hyn : y ≠ 0 := fun h => by
      have := hy.2; rw [h, inner_zero_left] at this; norm_num at this
    have hyn_pos : 0 < ‖y‖ := norm_pos_iff.mpr hyn
    let z : Rn n := (x + t • u) + (r / (2 * ‖y‖)) • y
    have hzK : z ∈ K := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      have : r / (2 * ‖y‖) * ‖y‖ = r / 2 := by field_simp [hyn_pos.ne']
      linarith
    have hle := hy.1 z hzK
    dsimp only [z] at hle
    rw [inner_add_right, inner_add_right, hy.2, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq] at hle
    have hpos_term : 0 < r / (2 * ‖y‖) * ‖y‖ ^ 2 := by positivity
    by_contra hge
    push Not at hge
    have : 0 ≤ t * inner ℝ y u := mul_nonneg ht.le hge
    linarith
  · intro hneg
    refine ⟨hu, ?_⟩
    by_contra hno
    push Not at hno
    have hex_y : ∀ k : ℕ, ∃ y ∈ polarBody K,
        1 ≤ inner ℝ y (x + ((1 : ℝ) / ((k : ℝ) + 1)) • u) := by
      intro k
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      let p : Rn n := x + ((1 : ℝ) / ((k : ℝ) + 1)) • u
      have hp_not_int : p ∉ interior K := hno _ hpos
      obtain ⟨f, hf⟩ :=
        geometric_hahn_banach_open_point hK.convex_interior isOpen_interior hp_not_int
      let v : Rn n := (InnerProductSpace.toDual ℝ (Rn n)).symm f
      have hv : ∀ z : Rn n, inner ℝ v z = f z := fun z => by simp [v]
      have hfp_pos : 0 < inner ℝ v p := by
        have hlt := hf 0 h0
        rw [← hv 0, ← hv p, inner_zero_right] at hlt
        exact hlt
      have hle_K : ∀ z ∈ K, inner ℝ v z ≤ inner ℝ v p := by
        intro z hz
        rw [← convexBody_closure_interior hK] at hz
        have hcont : Continuous (fun w : Rn n => inner ℝ v w) :=
          continuous_const.inner continuous_id
        have hle_int : ∀ w ∈ interior K, inner ℝ v w ≤ inner ℝ v p := fun w hw => by
          rw [hv w, hv p]; exact (hf w hw).le
        exact le_on_closure hle_int hcont.continuousOn continuousOn_const hz
      obtain ⟨z_max, hz_maxK, hz_max⟩ := hK.isCompact.exists_isMaxOn hK.nonempty
        (continuous_const.inner continuous_id : Continuous fun w : Rn n => inner ℝ v w).continuousOn
      let M : ℝ := inner ℝ v z_max
      have hM_le : M ≤ inner ℝ v p := hle_K z_max hz_maxK
      have hM_pos : 0 < M := by
        obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
        have hv_ne : v ≠ 0 := fun h => by
          rw [h, inner_zero_left] at hfp_pos; exact lt_irrefl 0 hfp_pos
        have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
        have hmem : (r / (2 * ‖v‖)) • v ∈ K := by
          apply hball
          rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (by positivity)]
          have : r / (2 * ‖v‖) * ‖v‖ = r / 2 := by field_simp [hvn.ne']
          linarith
        have hin : inner ℝ v ((r / (2 * ‖v‖)) • v) ≤ M := hz_max hmem
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at hin
        exact lt_of_lt_of_le (by positivity) hin
      refine ⟨M⁻¹ • v, ?_, ?_⟩
      · intro z hz
        rw [real_inner_smul_left]
        calc M⁻¹ * inner ℝ v z ≤ M⁻¹ * M :=
              mul_le_mul_of_nonneg_left (hz_max hz) (inv_nonneg.mpr hM_pos.le)
          _ = 1 := inv_mul_cancel₀ hM_pos.ne'
      · rw [real_inner_smul_left]
        calc (1 : ℝ) = M⁻¹ * M := (inv_mul_cancel₀ hM_pos.ne').symm
          _ ≤ M⁻¹ * inner ℝ v p := mul_le_mul_of_nonneg_left hM_le (inv_nonneg.mpr hM_pos.le)
    choose y hy_pol hy_ge using hex_y
    obtain ⟨y₀, hy₀_pol, φ, hφ_strict, hy_lim⟩ := (polarBody_isCompact h0).tendsto_subseq hy_pol
    have hε_lim : Tendsto (fun k : ℕ => ((1 : ℝ) / ((φ k : ℝ) + 1))) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_strict.tendsto_atTop
    have hp_lim : Tendsto (fun k : ℕ => x + ((1 : ℝ) / ((φ k : ℝ) + 1)) • u) atTop (𝓝 x) := by
      simpa using tendsto_const_nhds.add (hε_lim.smul_const u)
    have hin_lim : Tendsto (fun k : ℕ => inner ℝ (y (φ k)) (x + ((1 : ℝ) / ((φ k : ℝ) + 1)) • u))
        atTop (𝓝 (inner ℝ y₀ x)) := hy_lim.inner hp_lim
    have hge1 : 1 ≤ inner ℝ y₀ x :=
      ge_of_tendsto hin_lim (Eventually.of_forall fun k => hy_ge (φ k))
    have hxK : x ∈ K := by rw [convexBody_frontier_eq hK] at hx; exact hx.1
    have hy₀_face : y₀ ∈ activeFace K x :=
      ⟨hy₀_pol, le_antisymm (hy₀_pol x hxK) hge1⟩
    have hnonneg_k : ∀ k : ℕ, 0 ≤ inner ℝ (y (φ k)) u := by
      intro k
      have h1 := hy_ge (φ k)
      rw [inner_add_right, real_inner_smul_right] at h1
      have h2 := hy_pol (φ k) x hxK
      have hpos : (0 : ℝ) < 1 / ((φ k : ℝ) + 1) := by positivity
      nlinarith
    have hnonneg : 0 ≤ inner ℝ y₀ u :=
      ge_of_tendsto (hy_lim.inner tendsto_const_nhds) (Eventually.of_forall hnonneg_k)
    linarith [hneg y₀ hy₀_face]

/-! ### Equivalence of illumination and homothetic covering in `ℝⁿ` -/

private lemma continuous_finset_inf' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => s.inf' hs (fun i => f i x)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    have hcont_a : Continuous (f a) := hf a (Finset.mem_cons_self a s)
    have hcont_s : Continuous (fun x => s.inf' hs (fun i => f i x)) :=
      ih fun i hi => hf i (Finset.mem_cons.mpr (Or.inr hi))
    have heq : (fun x => (s.cons a ha).inf' (Finset.cons_nonempty ha) (fun i => f i x)) =
        fun x => min (f a x) (s.inf' hs (fun i => f i x)) := by
      ext x; rw [Finset.inf'_cons]
    rw [heq]
    exact hcont_a.min hcont_s

/-- Illumination by `m > 0` directions implies covering by `m` uniform smaller positive homothets
in `ℝⁿ`. -/
theorem covering_of_illuminatesBoundary {n : ℕ} {K : Set (Rn n)} (hK : IsConvexBody K)
    {m : ℕ} (hm : 0 < m) {u : Fin m → Rn n} (hillum : IlluminatesBoundary K u) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ v : Fin m → Rn n,
      K ⊆ ⋃ i : Fin m, (fun x => r • x + v i) '' K := by
  -- Step A: interior-translate cover `K ⊆ ⋃ i, (int K) + w i`.
  let W : ℕ → Set (Rn n) := fun k =>
    ⋃ i : Fin m, (fun x : Rn n => x + ((1 : ℝ) / ((k : ℝ) + 1)) • u i) ⁻¹' interior K
  have hW_open : ∀ k : ℕ, IsOpen (W k) := fun k =>
    isOpen_iUnion fun i => isOpen_interior.preimage (continuous_id.add continuous_const)
  have hW_mono : ∀ {k N : ℕ}, k ≤ N → ∀ {x : Rn n}, x ∈ K → x ∈ W k → x ∈ W N := by
    intro k N hkN x hxK hxW
    simp only [W, mem_iUnion, mem_preimage] at hxW ⊢
    obtain ⟨i, hi⟩ := hxW
    refine ⟨i, ?_⟩
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    let θ : ℝ := ((k : ℝ) + 1) / ((N : ℝ) + 1)
    have hθ0 : 0 < θ := div_pos hk_pos hN_pos
    have hθ1 : θ ≤ 1 := by
      rw [div_le_one hN_pos]; exact_mod_cast Nat.add_le_add_right hkN 1
    have hcombo : (1 - θ) • x + θ • (x + ((1 : ℝ) / ((k : ℝ) + 1)) • u i) =
        x + ((1 : ℝ) / ((N : ℝ) + 1)) • u i := by
      rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, smul_smul]
      congr 2; dsimp only [θ]; field_simp [hk_pos.ne', hN_pos.ne']
    rw [← hcombo]
    exact convex_interior_segment_of_mem hK.convex hi hxK hθ0 hθ1
  have hcover : K ⊆ ⋃ k : ℕ, W k := by
    intro x hxK
    rw [mem_iUnion]
    by_cases hxint : x ∈ interior K
    · let i₀ : Fin m := ⟨0, hm⟩
      obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hxint)
      obtain ⟨k, hk⟩ := exists_nat_gt (‖u i₀‖ / ρ)
      refine ⟨k, ?_⟩
      simp only [W, mem_iUnion, mem_preimage]
      refine ⟨i₀, ?_⟩
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hdist : dist (x + ((1 : ℝ) / ((k : ℝ) + 1)) • u i₀) x < ρ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos one_pos hk_pos), one_div]
        have hlt : ‖u i₀‖ / ρ < (k : ℝ) + 1 := hk.trans (lt_add_one _)
        have hmul : ‖u i₀‖ < ((k : ℝ) + 1) * ρ := (div_lt_iff₀ hρ).mp hlt
        rw [inv_mul_lt_iff₀ hk_pos]; linarith
      exact interior_maximal hball isOpen_ball (Metric.mem_ball.mpr hdist)
    · have hxfr : x ∈ frontier K := by rw [convexBody_frontier_eq hK]; exact ⟨hxK, hxint⟩
      obtain ⟨i, _, t, ht, hxt⟩ := hillum x hxfr
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / t)
      refine ⟨k, ?_⟩
      simp only [W, mem_iUnion, mem_preimage]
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
      exact convex_interior_segment_of_mem hK.convex hxt hxK hθ0 hθ1
  obtain ⟨s, hs⟩ := hK.isCompact.elim_finite_subcover W hW_open hcover
  let N : ℕ := s.sup id
  let w : Fin m → Rn n := fun i => -(((1 : ℝ) / ((N : ℝ) + 1)) • u i)
  have hcov : K ⊆ ⋃ i : Fin m, (fun x => x + w i) '' interior K := by
    intro x hxK
    have hx_union := hs hxK
    simp only [mem_iUnion, exists_prop] at hx_union
    obtain ⟨k, hks, hxk⟩ := hx_union
    have hxN : x ∈ W N := hW_mono (Finset.le_sup (f := id) hks) hxK hxk
    simp only [W, mem_iUnion, mem_preimage] at hxN
    obtain ⟨i, hi⟩ := hxN
    rw [mem_iUnion]
    refine ⟨i, x + ((1 : ℝ) / ((N : ℝ) + 1)) • u i, hi, ?_⟩
    dsimp only [w]; abel
  -- Step B: shrink by gauge max to get uniform ratio `r ∈ (0, 1)`.
  obtain ⟨p₀, hp₀⟩ := hK.interior_nonempty
  let T : Rn n ≃ₜ Rn n := Homeomorph.addRight (-p₀)
  let K₀ : Set (Rn n) := T '' K
  have hK₀ : IsConvexBody K₀ := by
    simpa [K₀, T] using isConvexBody_image_affine hK (ContinuousLinearEquiv.refl ℝ (Rn n)) (-p₀)
  have hK₀_int : interior K₀ = T '' interior K := (T.image_interior K).symm
  have h0_int : (0 : Rn n) ∈ interior K₀ := by
    rw [hK₀_int]; exact ⟨p₀, hp₀, by simp [T]⟩
  have hne_fin : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let f : Rn n → ℝ := fun y =>
    (Finset.univ : Finset (Fin m)).inf' hne_fin (fun i => gauge K₀ (y - w i))
  have hf_cont : Continuous f := by
    refine continuous_finset_inf' Finset.univ hne_fin _ fun i _ => ?_
    exact (continuous_gauge hK₀.convex (mem_interior_iff_mem_nhds.mp h0_int)).comp
      (continuous_id.sub continuous_const)
  have hf_lt_one : ∀ y ∈ K₀, f y < 1 := by
    rintro y ⟨x, hxK, rfl⟩
    have hx_cov := hcov hxK
    rw [mem_iUnion] at hx_cov
    obtain ⟨i, z, hz_int, hzx⟩ := hx_cov
    have hmem : T x - w i ∈ interior K₀ := by
      rw [hK₀_int]
      refine ⟨z, hz_int, ?_⟩
      change z + -p₀ = (x + -p₀) - w i
      dsimp only at hzx; rw [← hzx]; abel
    have hlt : gauge K₀ (T x - w i) < 1 :=
      (gauge_lt_one_iff_mem_interior hK₀.convex (mem_interior_iff_mem_nhds.mp h0_int)).mpr hmem
    exact lt_of_le_of_lt (Finset.inf'_le (f := fun j => gauge K₀ (T x - w j)) (Finset.mem_univ i)) hlt
  obtain ⟨y_max, hy_max_mem, hy_max⟩ :=
    hK₀.isCompact.exists_isMaxOn hK₀.nonempty hf_cont.continuousOn
  let r : ℝ := max (1 / 2) (f y_max)
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hr1 : r < 1 := max_lt (by norm_num) (hf_lt_one y_max hy_max_mem)
  refine ⟨r, hr0, hr1, fun i => w i + (1 - r) • p₀, ?_⟩
  intro x hxK
  have hyK₀ : T x ∈ K₀ := mem_image_of_mem T hxK
  have hfle : f (T x) ≤ r := (hy_max hyK₀).trans (le_max_right _ _)
  obtain ⟨i, _, hi_eq⟩ := Finset.exists_mem_eq_inf' hne_fin (fun j => gauge K₀ (T x - w j))
  have hgi : gauge K₀ (T x - w i) ≤ r := by
    change f (T x) = gauge K₀ (T x - w i) at hi_eq; linarith
  have hscaled : r⁻¹ • (T x - w i) ∈ K₀ := by
    have hmem_cl := (gauge_le_one_iff_mem_closure hK₀.convex (mem_interior_iff_mem_nhds.mp h0_int)
      (x := r⁻¹ • (T x - w i))).mp (by
        rw [gauge_smul_of_nonneg (inv_nonneg.mpr hr0.le), smul_eq_mul]
        calc r⁻¹ * gauge K₀ (T x - w i) ≤ r⁻¹ * r :=
              mul_le_mul_of_nonneg_left hgi (inv_nonneg.mpr hr0.le)
          _ = 1 := inv_mul_cancel₀ hr0.ne')
    rwa [hK₀.isClosed.closure_eq] at hmem_cl
  obtain ⟨q, hqK, hq_eq⟩ := hscaled
  rw [mem_iUnion]
  refine ⟨i, q, hqK, ?_⟩
  have hmul : r • (q + -p₀) = (x + -p₀) - w i := by
    change r • T q = T x - w i; rw [hq_eq, smul_inv_smul₀ hr0.ne']
  have hx_eq : x = r • q + (w i + (1 - r) • p₀) := by
    rw [smul_add, smul_neg] at hmul
    rw [sub_smul, one_smul]
    calc x = (x + -p₀ - w i) + w i + p₀ := by abel
      _ = (r • q + -(r • p₀)) + w i + p₀ := by rw [← hmul]
      _ = r • q + (w i + (p₀ - r • p₀)) := by abel
  exact hx_eq.symm

/-! ### `n`-Step Convex Box Interpolation and Difference-Body Cube Stability -/

/-- **`n`-Step Convex Box Interpolation Lemma**: If `K ⊆ ℝⁿ` is convex and for every sign vector
`s ∈ {±1}ⁿ` there exists `p ∈ K` with `s i * p i ≥ c` for all `i : Fin n` (`c ≥ 0`), then
`c • unitCube n ⊆ K`. -/
lemma convex_contains_box_of_corners {n : ℕ} {K : Set (Rn n)} (hK : Convex ℝ K)
    {c : ℝ} (hc : 0 ≤ c)
    (hcorners : ∀ s : Fin n → ℝ, (∀ i, s i = 1 ∨ s i = -1) →
      ∃ p ∈ K, ∀ i : Fin n, c ≤ s i * p i) :
    (fun z : Rn n => c • z) '' unitCube n ⊆ K := by
  rintro _ ⟨z, hz, rfl⟩
  have hz_b : ∀ i : Fin n, -c ≤ (c • z) i ∧ (c • z) i ≤ c := fun i => by
    have := abs_le.mp (hz i)
    simp only [PiLp.smul_apply, smul_eq_mul]
    constructor <;> nlinarith
  have hind : ∀ k : ℕ, k ≤ n →
      ∀ s : Fin n → ℝ, (∀ i, s i = 1 ∨ s i = -1) →
        ∃ p ∈ K, (∀ i : Fin n, i.val < k → p i = (c • z) i) ∧
                 (∀ i : Fin n, k ≤ i.val → c ≤ s i * p i) := by
    intro k hk
    induction k with
    | zero =>
      intro s hs
      obtain ⟨p, hpK, hp⟩ := hcorners s hs
      exact ⟨p, hpK, fun i hi => absurd hi (Nat.not_lt_zero _), fun i _ => hp i⟩
    | succ k ih =>
      intro s hs
      have hk_lt : k < n := Nat.lt_of_succ_le hk
      let j : Fin n := ⟨k, hk_lt⟩
      let s_pos : Fin n → ℝ := Function.update s j 1
      let s_neg : Fin n → ℝ := Function.update s j (-1)
      have hs_pos : ∀ i, s_pos i = 1 ∨ s_pos i = -1 := fun i => by
        by_cases hij : i = j
        · subst hij; simp [s_pos]
        · simp [s_pos, hij, hs i]
      have hs_neg : ∀ i, s_neg i = 1 ∨ s_neg i = -1 := fun i => by
        by_cases hij : i = j
        · subst hij; simp [s_neg]
        · simp [s_neg, hij, hs i]
      obtain ⟨p_pos, hp_posK, hp_pos_eq, hp_pos_ge⟩ := ih (Nat.le_of_lt hk_lt) s_pos hs_pos
      obtain ⟨p_neg, hp_negK, hp_neg_eq, hp_neg_ge⟩ := ih (Nat.le_of_lt hk_lt) s_neg hs_neg
      have hpos_j : c ≤ p_pos j := by
        have := hp_pos_ge j (le_refl k); simpa [s_pos] using this
      have hneg_j : p_neg j ≤ -c := by
        have := hp_neg_ge j (le_refl k); simp [s_neg] at this; linarith
      have hzj := hz_b j
      have hjval : j.val = k := rfl
      by_cases hden : p_pos j = p_neg j
      · refine ⟨p_pos, hp_posK, ?_, ?_⟩
        · intro i hi
          by_cases hik : i.val < k
          · exact hp_pos_eq i hik
          · have hij : i = j := Fin.ext (by omega)
            subst hij; linarith
        · intro i hi
          have hij : i ≠ j := fun h => by subst h; omega
          have := hp_pos_ge i (by omega)
          simpa [s_pos, hij] using this
      · have hlt : p_neg j < p_pos j := lt_of_le_of_ne (by linarith) (Ne.symm hden)
        let t : ℝ := ((c • z) j - p_neg j) / (p_pos j - p_neg j)
        have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
        have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        refine ⟨(1 - t) • p_neg + t • p_pos, hK hp_negK hp_posK (by linarith) ht0 (by ring), ?_, ?_⟩
        · intro i hi
          change (1 - t) * p_neg i + t * p_pos i = (c • z) i
          by_cases hik : i.val < k
          · rw [hp_neg_eq i hik, hp_pos_eq i hik]; ring
          · have hij : i = j := Fin.ext (by omega)
            subst hij; dsimp only [t]; field_simp [ne_of_gt (sub_pos.mpr hlt)]; ring
        · intro i hi
          have hij : i ≠ j := fun h => by subst h; omega
          have h1 : c ≤ s i * p_neg i := by simpa [s_neg, hij] using hp_neg_ge i (by omega)
          have h2 : c ≤ s i * p_pos i := by simpa [s_pos, hij] using hp_pos_ge i (by omega)
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          have hlin : s i * ((1 - t) * p_neg i + t * p_pos i) =
              (1 - t) * (s i * p_neg i) + t * (s i * p_pos i) := by ring
          rw [hlin]; nlinarith
  obtain ⟨p, hpK, hpeq, _⟩ := hind n (le_refl n) (fun _ => 1) (fun _ => Or.inl rfl)
  have hEq : p = c • z := by ext i; exact hpeq i i.isLt
  show c • z ∈ K
  rwa [← hEq]

/-- **All-Dimension Difference-Body Cube Stability Lemma**: For EVERY `n : ℕ`, if `K ⊂ ℝⁿ` is a
compact convex body whose halved difference body `S = (1/2)(K - K)` satisfies
`(1 - α) • unitCube n ⊆ S ⊆ unitCube n` (`0 ≤ α ≤ 1/2`), then there exists `t : Rn n` such that
`(1 - 2 * α) • unitCube n ⊆ (fun x => x + t) '' K ⊆ unitCube n`. -/
theorem diff_body_cube_stability {n : ℕ} {K : Set (Rn n)} (hK : IsConvexBody K) {α : ℝ}
    (_hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    (hS_inner : (fun z : Rn n => (1 - α) • z) '' unitCube n ⊆ halvedDiff K)
    (hS_outer : halvedDiff K ⊆ unitCube n) :
    ∃ t : Rn n,
      (fun z : Rn n => (1 - 2 * α) • z) '' unitCube n ⊆ (fun x => x + t) '' K ∧
      (fun x => x + t) '' K ⊆ unitCube n := by
  have hKne : K.Nonempty := hK.nonempty
  have hmax : ∀ i : Fin n, ∃ x ∈ K, ∀ y ∈ K, y i ≤ x i := fun i =>
    hK.isCompact.exists_isMaxOn hKne
      ((continuous_apply i).comp (EuclideanSpace.equiv (Fin n) ℝ).continuous).continuousOn
  have hmin : ∀ i : Fin n, ∃ x ∈ K, ∀ y ∈ K, x i ≤ y i := fun i =>
    hK.isCompact.exists_isMinOn hKne
      ((continuous_apply i).comp (EuclideanSpace.equiv (Fin n) ℝ).continuous).continuousOn
  choose xmax hxmaxK hxmax using hmax
  choose xmin hxminK hxmin using hmin
  let t : Rn n := ofCoords (fun i => -((xmax i i + xmin i i) / 2))
  let Kt : Set (Rn n) := (fun x => x + t) '' K
  have hKt_outer : Kt ⊆ unitCube n := by
    rintro _ ⟨x, hx, rfl⟩ i
    have hdiff_mem : (1 / 2 : ℝ) • (xmax i - xmin i) ∈ halvedDiff K :=
      ⟨xmax i, hxmaxK i, xmin i, hxminK i, rfl⟩
    have hdiff_le : |(1 / 2 : ℝ) * (xmax i i - xmin i i)| ≤ 1 := hS_outer hdiff_mem i
    have hw : xmax i i - xmin i i ≤ 2 := by have := (abs_le.mp hdiff_le).2; linarith
    have hlo : xmin i i ≤ x i := hxmin i x hx
    have hhi : x i ≤ xmax i i := hxmax i x hx
    change |x i + -((xmax i i + xmin i i) / 2)| ≤ 1
    rw [abs_le]; constructor <;> linarith
  have hKt_inner : (fun z : Rn n => (1 - 2 * α) • z) '' unitCube n ⊆ Kt := by
    have hKt_conv : Convex ℝ Kt :=
      (isConvexBody_image_affine hK (ContinuousLinearEquiv.refl ℝ (Rn n)) t).convex
    refine convex_contains_box_of_corners hKt_conv (by linarith) ?_
    intro s hs
    let σ : Rn n := ofCoords s
    have hσ_cube : σ ∈ unitCube n := fun i => by
      change |s i| ≤ 1; rcases hs i with h | h <;> rw [h] <;> norm_num
    have hmemS : (1 - α) • σ ∈ halvedDiff K := hS_inner ⟨σ, hσ_cube, rfl⟩
    rcases hmemS with ⟨a, haK, b, hbK, hab⟩
    let at' := a + t
    let bt' := b + t
    have hat_mem : at' ∈ Kt := mem_image_of_mem _ haK
    have hbt_mem : bt' ∈ Kt := mem_image_of_mem _ hbK
    have hbt_cube : ∀ i : Fin n, |bt' i| ≤ 1 := hKt_outer hbt_mem
    refine ⟨at', hat_mem, fun i => ?_⟩
    have hdiff_eq : (1 / 2 : ℝ) * (at' i - bt' i) = (1 - α) * s i := by
      have := congrArg (fun v : Rn n => v i) hab
      simp only [at', bt', σ, ofCoords_apply, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul] at this ⊢
      linarith
    have hbi := abs_le.mp (hbt_cube i)
    rcases hs i with h | h <;> rw [h] at hdiff_eq ⊢ <;> linarith
  exact ⟨t, hKt_inner, hKt_outer⟩

end

end HadwigerNd
