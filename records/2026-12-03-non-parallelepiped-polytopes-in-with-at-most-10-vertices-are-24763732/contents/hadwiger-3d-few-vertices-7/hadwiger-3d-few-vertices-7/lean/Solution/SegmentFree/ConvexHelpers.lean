import Solution.Interfaces

open Set Metric Topology
open scoped Pointwise

namespace Hadwiger3D.SegmentFreeAux

noncomputable section

section NormedHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Lemma 2.11(i): Half-open segment from a point in `C` to an interior point lies in `interior C`. -/
lemma convex_interior_segment_mem {C : Set E} (hconv : Convex ℝ C)
    {p x : E} (hp : p ∈ interior C) (hx : x ∈ C) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (1 - t) • x + t • p ∈ interior C := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hp ⊢
  rcases hp with ⟨r, hr, hball⟩
  refine ⟨t * r, mul_pos ht0 hr, fun y hy => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hy
  let z : E := p + t⁻¹ • (y - ((1 - t) • x + t • p))
  have hz_ball : z ∈ Metric.ball p r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : z - p = t⁻¹ • (y - ((1 - t) • x + t • p)) := by simp [z]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht0)]
    calc
      t⁻¹ * ‖y - ((1 - t) • x + t • p)‖ < t⁻¹ * (t * r) :=
        mul_lt_mul_of_pos_left hy (inv_pos.mpr ht0)
      _ = r := by field_simp
  have hzC : z ∈ C := hball hz_ball
  have hy_eq : y = (1 - t) • x + t • z := by
    simp only [z, smul_add, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
    abel
  rw [hy_eq]
  exact hconv hx hzC (sub_nonneg.mpr ht1) ht0.le (by ring)

/-- Lemma 2.11(ii): A closed convex set with nonempty interior equals `closure (interior C)`. -/
lemma closure_interior_eq_of_convex {C : Set E} (hclosed : IsClosed C) (hconv : Convex ℝ C)
    (hne : (interior C).Nonempty) : closure (interior C) = C := by
  apply Subset.antisymm
  · exact closure_minimal interior_subset hclosed
  · intro x hx
    rcases hne with ⟨p, hp⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨t, ht0, ht1, htε⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t * ‖p - x‖ < ε := by
      refine ⟨min 1 (ε / (2 * (‖p - x‖ + 1))), ?_, min_le_left _ _, ?_⟩
      · exact lt_min zero_lt_one (div_pos hε (by positivity))
      · have hle : min 1 (ε / (2 * (‖p - x‖ + 1))) ≤ ε / (2 * (‖p - x‖ + 1)) := min_le_right _ _
        have hpos : (0 : ℝ) < 2 * (‖p - x‖ + 1) := by positivity
        calc
          min 1 (ε / (2 * (‖p - x‖ + 1))) * ‖p - x‖
              ≤ (ε / (2 * (‖p - x‖ + 1))) * ‖p - x‖ :=
                mul_le_mul_of_nonneg_right hle (norm_nonneg _)
          _ < (ε / (2 * (‖p - x‖ + 1))) * (2 * (‖p - x‖ + 1)) := by
                apply mul_lt_mul_of_pos_left _ (div_pos hε hpos)
                linarith [norm_nonneg (p - x)]
          _ = ε := by field_simp
    refine ⟨(1 - t) • x + t • p, convex_interior_segment_mem hconv hp hx ht0 ht1, ?_⟩
    rw [dist_eq_norm]
    have hdiff : x - ((1 - t) • x + t • p) = (-t) • (p - x) := by module
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht0]
    exact htε

/-- Frontier of a closed set is `C \ interior C`. -/
lemma frontier_eq_diff_interior_of_isClosed {X : Type*} [TopologicalSpace X] {C : Set X}
    (hclosed : IsClosed C) : frontier C = C \ interior C := by
  rw [frontier, hclosed.closure_eq]

omit [NormedSpace ℝ E] in
/-- A set containing `0` in its interior contains some positive closed ball around `0`. -/
lemma exists_closedBall_subset_of_zero_mem_interior {C : Set E} (h0 : (0 : E) ∈ interior C) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall (0 : E) r ⊆ C := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h0
  rcases h0 with ⟨r, hr, hball⟩
  refine ⟨r / 2, half_pos hr, Subset.trans ?_ hball⟩
  exact Metric.closedBall_subset_ball (half_lt_self hr)

/-- A set containing `0` in its interior is absorbent. -/
lemma absorbent_of_zero_mem_interior {C : Set E} (h0 : (0 : E) ∈ interior C) :
    Absorbent ℝ C :=
  absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp h0)

/-- Nonemptiness of the gauge-defining set `{t > 0 | x ∈ t • C}` when `0 ∈ interior C`. -/
lemma gauge_set_nonempty_of_zero_mem_interior {C : Set E} (h0 : (0 : E) ∈ interior C) (x : E) :
    {t : ℝ | 0 < t ∧ x ∈ t • C}.Nonempty := by
  rcases exists_closedBall_subset_of_zero_mem_interior h0 with ⟨r, hr, hball⟩
  have hpos : 0 < (‖x‖ + 1) / r := div_pos (by positivity) hr
  refine ⟨(‖x‖ + 1) / r, hpos, ((‖x‖ + 1) / r)⁻¹ • x, hball ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hpos)]
    have h1 : ‖x‖ ≤ ‖x‖ + 1 := le_add_of_nonneg_right zero_le_one
    rw [inv_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < ‖x‖ + 1)]
    nlinarith
  · dsimp only
    rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

/-- `C` containing a closed ball around `0` implies `gauge C x ≤ ‖x‖ / r`. -/
lemma gauge_le_div_of_closedBall_subset {C : Set E} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall (0 : E) r ⊆ C) (x : E) :
    gauge C x ≤ ‖x‖ / r := by
  by_cases hx : x = 0
  · subst hx
    simp [gauge_zero]
  · have hpos : 0 < ‖x‖ / r := div_pos (norm_pos_iff.mpr hx) hr
    refine gauge_le_of_mem hpos.le ?_
    refine ⟨(‖x‖ / r)⁻¹ • x, ?_, ?_⟩
    · apply hball
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hpos)]
      have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      field_simp
      exact le_rfl
    · dsimp only
      rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

/-- `C ⊆ closedBall 0 R` with `0 ∈ interior C` implies `‖x‖ / R ≤ gauge C x`. -/
lemma div_le_gauge_of_subset_closedBall {C : Set E} {R : ℝ} (hR : 0 < R)
    (h0 : (0 : E) ∈ interior C) (hsub : C ⊆ Metric.closedBall (0 : E) R) (x : E) :
    ‖x‖ / R ≤ gauge C x := by
  have hne := gauge_set_nonempty_of_zero_mem_interior h0 x
  refine le_csInf hne ?_
  rintro t ⟨ht, y, hyC, rfl⟩
  have hyR : ‖y‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hsub hyC
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, div_le_iff₀ hR]
  exact mul_le_mul_of_nonneg_left hyR ht.le

/-- Positivity of `gauge C x` for `x ≠ 0` when `C` is compact and `0 ∈ interior C`. -/
lemma gauge_pos_of_ne_zero {C : Set E} (hcomp : IsCompact C) (h0 : (0 : E) ∈ interior C)
    {x : E} (hx : x ≠ 0) : 0 < gauge C x := by
  rcases hcomp.isBounded.subset_closedBall (0 : E) with ⟨R, hsub⟩
  let R' := max R 1
  have hR' : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hsub' : C ⊆ Metric.closedBall (0 : E) R' :=
    hsub.trans (Metric.closedBall_subset_closedBall (le_max_left R 1))
  have hlb := div_le_gauge_of_subset_closedBall hR' h0 hsub' x
  exact lt_of_lt_of_le (div_pos (norm_pos_iff.mpr hx) hR') hlb

/-- Continuity of `gauge C` when `C` is convex with `0 ∈ interior C`. -/
lemma gauge_continuous_of_zero_mem_interior {C : Set E} (hconv : Convex ℝ C)
    (h0 : (0 : E) ∈ interior C) : Continuous (gauge C) := by
  rcases exists_closedBall_subset_of_zero_mem_interior h0 with ⟨r, hr, hball⟩
  have habs := absorbent_of_zero_mem_interior h0
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε * r, mul_pos hε hr, fun y hy => ?_⟩
  rw [Real.dist_eq]
  have hxy : gauge C x - gauge C y ≤ gauge C (x - y) := by
    have h1 : gauge C x = gauge C ((x - y) + y) := by simp
    rw [h1]
    linarith [gauge_add_le hconv habs (x - y) y]
  have hyx : gauge C y - gauge C x ≤ gauge C (y - x) := by
    have h1 : gauge C y = gauge C ((y - x) + x) := by simp
    rw [h1]
    linarith [gauge_add_le hconv habs (y - x) x]
  have h1 : gauge C (x - y) ≤ ‖x - y‖ / r := gauge_le_div_of_closedBall_subset hr hball (x - y)
  have h2 : gauge C (y - x) ≤ ‖y - x‖ / r := gauge_le_div_of_closedBall_subset hr hball (y - x)
  rw [norm_sub_rev] at h2
  rw [dist_eq_norm, norm_sub_rev] at hy
  have hdiv : ‖x - y‖ / r < ε := (div_lt_iff₀ hr).mpr hy
  rw [abs_lt]
  constructor <;> linarith

/-- If `gauge C x < r` (`r > 0`) for convex `C` with `0 ∈ interior C`, then `r⁻¹ • x ∈ C`. -/
lemma inv_smul_mem_of_gauge_lt {C : Set E} (hconv : Convex ℝ C) (h0 : (0 : E) ∈ interior C)
    {x : E} {r : ℝ} (hr : 0 < r) (hlt : gauge C x < r) : r⁻¹ • x ∈ C := by
  have hne := gauge_set_nonempty_of_zero_mem_interior h0 x
  obtain ⟨t, ⟨ht, y, hyC, rfl⟩, htr⟩ := exists_lt_of_csInf_lt hne hlt
  have h0C : (0 : E) ∈ C := interior_subset h0
  have hcomb : r⁻¹ • (t • y) = (t / r) • y + (1 - t / r) • (0 : E) := by
    simp [smul_smul, div_eq_inv_mul]
  rw [hcomb]
  exact hconv hyC h0C (div_nonneg ht.le hr.le)
    (sub_nonneg.mpr ((div_le_one hr).mpr htr.le)) (by ring)

/-- Characterization `x ∈ C ↔ gauge C x ≤ 1` for closed convex `C` with `0 ∈ interior C`. -/
lemma mem_iff_gauge_le_one {C : Set E} (hclosed : IsClosed C) (hconv : Convex ℝ C)
    (h0 : (0 : E) ∈ interior C) (x : E) : x ∈ C ↔ gauge C x ≤ 1 := by
  constructor
  · exact gauge_le_one_of_mem
  · intro hle
    have hseq : ∀ n : ℕ, ((1 : ℝ) + 1 / ((n : ℝ) + 1))⁻¹ • x ∈ C := by
      intro n
      have hpos : (0 : ℝ) < 1 + 1 / ((n : ℝ) + 1) := by positivity
      have ht : gauge C x < 1 + 1 / ((n : ℝ) + 1) := by
        have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      exact inv_smul_mem_of_gauge_lt hconv h0 hpos ht
    have htend : Filter.Tendsto (fun n : ℕ => ((1 : ℝ) + 1 / ((n : ℝ) + 1))⁻¹ • x)
        Filter.atTop (𝓝 x) := by
      have h1 : Filter.Tendsto (fun n : ℕ => ((1 : ℝ) + 1 / ((n : ℝ) + 1))⁻¹)
          Filter.atTop (𝓝 (1 : ℝ)) := by
        have hinv : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1))
            Filter.atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
        have hadd := hinv.const_add (1 : ℝ)
        simpa using hadd.inv₀ (by norm_num)
      simpa using h1.smul_const x
    exact hclosed.mem_of_tendsto htend (Filter.Eventually.of_forall hseq)

/-- Characterization `x ∈ interior C ↔ gauge C x < 1` for closed convex `C` with `0 ∈ interior C`. -/
lemma mem_interior_iff_gauge_lt_one {C : Set E} (hclosed : IsClosed C) (hconv : Convex ℝ C)
    (h0 : (0 : E) ∈ interior C) (x : E) : x ∈ interior C ↔ gauge C x < 1 := by
  constructor
  · intro hx
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
    rcases hx with ⟨r, hr, hball⟩
    by_cases hx0 : x = 0
    · subst hx0; simp [gauge_zero]
    · have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      let ε : ℝ := r / (2 * ‖x‖)
      have hε : 0 < ε := div_pos hr (by positivity)
      have hmem : (1 + ε) • x ∈ C := by
        apply hball
        rw [Metric.mem_ball, dist_eq_norm]
        have : (1 + ε) • x - x = ε • x := by module
        rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
        dsimp [ε]
        field_simp
        linarith
      have hle : gauge C ((1 + ε) • x) ≤ 1 := gauge_le_one_of_mem hmem
      rw [gauge_smul_of_nonneg (by linarith), smul_eq_mul] at hle
      have hg_nonneg : 0 ≤ gauge C x := gauge_nonneg x
      nlinarith
  · intro hlt
    have hopen : IsOpen {y : E | gauge C y < 1} :=
      isOpen_lt (gauge_continuous_of_zero_mem_interior hconv h0) continuous_const
    have hsub : {y : E | gauge C y < 1} ⊆ C := fun y hy =>
      (mem_iff_gauge_le_one hclosed hconv h0 y).mpr (le_of_lt hy)
    exact interior_maximal hsub hopen hlt

/-- Characterization `x ∈ frontier C ↔ gauge C x = 1` for closed convex `C` with `0 ∈ interior C`. -/
lemma mem_frontier_iff_gauge_eq_one {C : Set E} (hclosed : IsClosed C) (hconv : Convex ℝ C)
    (h0 : (0 : E) ∈ interior C) (x : E) : x ∈ frontier C ↔ gauge C x = 1 := by
  rw [frontier_eq_diff_interior_of_isClosed hclosed, mem_sdiff,
    mem_iff_gauge_le_one hclosed hconv h0, mem_interior_iff_gauge_lt_one hclosed hconv h0]
  constructor
  · rintro ⟨hle, hnotlt⟩; linarith
  · intro heq; exact ⟨heq.le, by linarith⟩

/-- For compact convex `C` with `0 ∈ interior C` and `u ≠ 0`, `(gauge C u)⁻¹ • u ∈ frontier C`. -/
lemma gauge_inv_smul_mem_frontier {C : Set E} (hcomp : IsCompact C) (hconv : Convex ℝ C)
    (h0 : (0 : E) ∈ interior C) {u : E} (hu : u ≠ 0) :
    (gauge C u)⁻¹ • u ∈ frontier C := by
  have hpos : 0 < gauge C u := gauge_pos_of_ne_zero hcomp h0 hu
  rw [mem_frontier_iff_gauge_eq_one hcomp.isClosed hconv h0,
    gauge_smul_of_nonneg (inv_nonneg.mpr hpos.le), smul_eq_mul, inv_mul_cancel₀ hpos.ne']

end NormedHelpers

section R3Helpers

/-- Lemma 2.12(ii): Supporting unit normal at every boundary point of a convex body in `ℝ³`. -/
lemma exists_supporting_normal_of_frontier {K : Set R3} (hK : IsConvexBody K)
    {x₀ : R3} (hx₀ : x₀ ∈ frontier K) :
    ∃ n : S2, ∀ x ∈ K, inner ℝ n.1 x ≤ inner ℝ n.1 x₀ := by
  rcases hK with ⟨hcomp, hconv, hne⟩
  have hx₀_not_int : x₀ ∉ interior K := by
    rw [frontier_eq_diff_interior_of_isClosed hcomp.isClosed] at hx₀
    exact hx₀.2
  obtain ⟨f, hsep⟩ := geometric_hahn_banach_open_point hconv.interior isOpen_interior hx₀_not_int
  let v : R3 := (InnerProductSpace.toDual ℝ R3).symm f
  have hv_apply : ∀ y : R3, f y = inner ℝ v y := by
    intro y
    rw [← (InnerProductSpace.toDual ℝ R3).apply_symm_apply f]
    rfl
  have hv_ne : v ≠ 0 := by
    intro hv0
    rcases hne with ⟨p, hp⟩
    have hlt := hsep p hp
    rw [hv_apply, hv_apply, hv0, inner_zero_left, inner_zero_left] at hlt
    exact lt_irrefl _ hlt
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let n : R3 := ‖v‖⁻¹ • v
  have hn_norm : ‖n‖ = 1 := by
    simp [n, norm_smul, inv_mul_cancel₀ hnv.ne']
  refine ⟨⟨n, by simpa [Metric.mem_sphere, dist_zero_right] using hn_norm⟩, ?_⟩
  have hle_int : ∀ y ∈ interior K, inner ℝ n y ≤ inner ℝ n x₀ := by
    intro y hy
    have hlt := hsep y hy
    rw [hv_apply, hv_apply] at hlt
    simp only [n, real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left hlt.le (inv_nonneg.mpr hnv.le)
  have hclosed_le : IsClosed {y : R3 | inner ℝ n y ≤ inner ℝ n x₀} :=
    isClosed_le (continuous_const.inner continuous_id) continuous_const
  intro x hx
  have hx_cl : x ∈ closure (interior K) := by
    rwa [closure_interior_eq_of_convex hcomp.isClosed hconv hne]
  exact closure_minimal hle_int hclosed_le hx_cl

/-- `supportFn K n` equals `inner ℝ n x₀` if `x₀ ∈ K` maximizes `inner ℝ n` on `K`. -/
lemma supportFn_eq_of_max {K : Set R3} {n x₀ : R3} (hx₀ : x₀ ∈ K)
    (hmax : ∀ x ∈ K, inner ℝ n x ≤ inner ℝ n x₀) :
    supportFn K n = inner ℝ n x₀ := by
  unfold supportFn
  apply le_antisymm
  · refine csSup_le ⟨inner ℝ x₀ n, x₀, hx₀, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [real_inner_comm n x]
    exact hmax x hx
  · refine le_csSup ?_ ⟨x₀, hx₀, real_inner_comm n x₀⟩
    refine ⟨inner ℝ n x₀, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [real_inner_comm n x]
    exact hmax x hx

/-- For compact `K` with `0 ∈ interior K` and `n ≠ 0`, `0 < supportFn K n`. -/
lemma supportFn_pos_of_zero_mem_interior {K : Set R3} (hcomp : IsCompact K)
    (h0 : (0 : R3) ∈ interior K) {n : R3} (hn : n ≠ 0) :
    0 < supportFn K n := by
  rcases exists_closedBall_subset_of_zero_mem_interior h0 with ⟨r, hr, hball⟩
  let x : R3 := (r / ‖n‖) • n
  have hxK : x ∈ K := by
    apply hball
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hr (norm_pos_iff.mpr hn))]
    have hnn : ‖n‖ ≠ 0 := norm_ne_zero_iff.mpr hn
    field_simp
    exact le_rfl
  have hbdd : BddAbove ((fun y : R3 => inner ℝ y n) '' K) :=
    (hcomp.image (continuous_id.inner continuous_const)).bddAbove
  have hle : inner ℝ x n ≤ supportFn K n := le_csSup hbdd ⟨x, hxK, rfl⟩
  have hval : inner ℝ x n = r * ‖n‖ := by
    simp only [x, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hnn : ‖n‖ ≠ 0 := norm_ne_zero_iff.mpr hn
    field_simp
  have hpos : 0 < r * ‖n‖ := mul_pos hr (norm_pos_iff.mpr hn)
  linarith

/-- If `x ∈ K`, then `inner ℝ n x ≤ supportFn K n` for compact `K`. -/
lemma inner_le_supportFn {K : Set R3} (hcomp : IsCompact K) (n : R3) {x : R3} (hx : x ∈ K) :
    inner ℝ n x ≤ supportFn K n := by
  have hbdd : BddAbove ((fun y : R3 => inner ℝ y n) '' K) :=
    (hcomp.image (continuous_id.inner continuous_const)).bddAbove
  rw [real_inner_comm]
  exact le_csSup hbdd ⟨x, hx, rfl⟩

end R3Helpers

end
end Hadwiger3D.SegmentFreeAux
