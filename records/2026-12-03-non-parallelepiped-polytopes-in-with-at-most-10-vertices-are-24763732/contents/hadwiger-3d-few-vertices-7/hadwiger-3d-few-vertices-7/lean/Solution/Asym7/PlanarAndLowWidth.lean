import Solution.Lassak.DualIllum
import Solution.Endgame

open Set Metric Filter Finset MeasureTheory
open scoped ENNReal Topology Pointwise

namespace Hadwiger3D
namespace Asym7

open Lassak

noncomputable section

/-! ### Part A: Asymmetric 2D Levi 4-Direction Illumination -/

/-- Active dual face of a 2D convex body `D ⊂ w⊥` at a boundary point `p`. -/
def activeFace2D {w : R3} (D : Set (Perp w)) (p : Perp w) : Set (Perp w) :=
  {q : Perp w | (∀ z ∈ D, inner ℝ q z ≤ 1) ∧ inner ℝ q p = 1}

/-- Dual illumination predicate in `w⊥`: `v ≠ 0` illuminates `p ∈ ∂D` in `D`. -/
def Illum2D {w : R3} (D : Set (Perp w)) (v p : Perp w) : Prop :=
  v ≠ 0 ∧ ∀ q ∈ activeFace2D D p, inner ℝ q v < 0

/-- Polar body in `Perp w` is compact when `0 ∈ interior D`. -/
lemma polar2D_isCompact {w : R3} {D : Set (Perp w)} (h0D : (0 : Perp w) ∈ interior D) :
    IsCompact {q : Perp w | ∀ z ∈ D, inner ℝ q z ≤ 1} := by
  have hcl : IsClosed {q : Perp w | ∀ z ∈ D, inner ℝ q z ≤ 1} := by
    have heq : {q : Perp w | ∀ z ∈ D, inner ℝ q z ≤ 1} =
        ⋂ z ∈ D, {q : Perp w | inner ℝ q z ≤ 1} := by ext q; simp
    rw [heq]
    exact isClosed_biInter fun z _ => isClosed_le (continuous_id.inner continuous_const) continuous_const
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0D)
  have hsub : {q : Perp w | ∀ z ∈ D, inner ℝ q z ≤ 1} ⊆ Metric.closedBall (0 : Perp w) (2 / r) := by
    intro q hq
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hq0 : q = 0
    · rw [hq0, norm_zero]; positivity
    · have hqn : 0 < ‖q‖ := norm_pos_iff.mpr hq0
      let z : Perp w := (r / (2 * ‖q‖)) • q
      have hzD : z ∈ D := by
        apply hball
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
        have : r / (2 * ‖q‖) * ‖q‖ = r / 2 := by field_simp [hqn.ne']
        linarith
      have hin := hq z hzD
      dsimp only [z] at hin
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at hin
      have h1 : r / (2 * ‖q‖) * ‖q‖ ^ 2 = r * ‖q‖ / 2 := by field_simp [hqn.ne']
      rw [h1] at hin
      rw [le_div_iff₀ hr_pos]; linarith
  exact (isCompact_closedBall (0 : Perp w) (2 / r)).of_isClosed_subset hcl hsub

/-- Every boundary point of a compact convex body `D ⊂ w⊥` (`0 ∈ int D`) has a supporting functional. -/
lemma activeFace2D_nonempty {w : R3} {D : Set (Perp w)}
    (hD_comp : IsCompact D) (hD_conv : Convex ℝ D) (h0D : (0 : Perp w) ∈ interior D)
    {p : Perp w} (hp : p ∈ frontier D) : (activeFace2D D p).Nonempty := by
  have hp_not_int : p ∉ interior D := (hD_comp.isClosed.frontier_eq ▸ hp).2
  obtain ⟨f, hsep⟩ := geometric_hahn_banach_open_point hD_conv.interior isOpen_interior hp_not_int
  let q₀ : Perp w := (InnerProductSpace.toDual ℝ (Perp w)).symm f
  have hfq : ∀ x : Perp w, f x = inner ℝ q₀ x := fun x => by
    simp [q₀, InnerProductSpace.toDual_symm_apply]
  have hpos : 0 < inner ℝ q₀ p := by
    have hlt := hsep 0 h0D
    rw [hfq, hfq, inner_zero_right] at hlt; exact hlt
  have hle_D : ∀ z ∈ D, inner ℝ q₀ z ≤ inner ℝ q₀ p := by
    intro z hzD
    have hcl : z ∈ closure (interior D) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      let t : ℝ := min (1 / 2) (ε / (2 * (‖z‖ + 1)))
      have ht0 : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
      have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
      refine ⟨(1 - t) • z + t • (0 : Perp w),
        SegmentFreeAux.convex_interior_segment_mem hD_conv h0D hzD ht0 ht1.le, ?_⟩
      rw [smul_zero, add_zero, dist_eq_norm, sub_smul, one_smul]
      have hsub : z - (z - t • z) = t • z := by abel
      rw [hsub, norm_smul, Real.norm_of_nonneg ht0.le]
      have hden : 0 < 2 * (‖z‖ + 1) := by positivity
      have hmul := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (ε / (2 * (‖z‖ + 1)))) (norm_nonneg z)
      have hlt : ε / (2 * (‖z‖ + 1)) * ‖z‖ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hden]; nlinarith [norm_nonneg z]
      exact hmul.trans_lt hlt
    have hcl_le : IsClosed {y : Perp w | inner ℝ q₀ y ≤ inner ℝ q₀ p} :=
      isClosed_le (continuous_const.inner continuous_id) continuous_const
    have hsub_int : interior D ⊆ {y : Perp w | inner ℝ q₀ y ≤ inner ℝ q₀ p} := fun y hy => by
      have hlt := hsep y hy; rw [hfq, hfq] at hlt; exact hlt.le
    exact hcl_le.closure_subset_iff.mpr hsub_int hcl
  refine ⟨(inner ℝ q₀ p)⁻¹ • q₀, fun z hz => ?_, ?_⟩
  · rw [real_inner_smul_left]
    calc (inner ℝ q₀ p)⁻¹ * inner ℝ q₀ z ≤ (inner ℝ q₀ p)⁻¹ * inner ℝ q₀ p :=
          mul_le_mul_of_nonneg_left (hle_D z hz) (inv_nonneg.mpr hpos.le)
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  · rw [real_inner_smul_left, inv_mul_cancel₀ hpos.ne']

/-- The union of active 2D faces over a compact subset `A ⊆ ∂D` is compact. -/
lemma activeFace2DUnion_isCompact {w : R3} {D A : Set (Perp w)}
    (h0D : (0 : Perp w) ∈ interior D) (hA : IsCompact A) :
    IsCompact (⋃ p ∈ A, activeFace2D D p) := by
  have hP := polar2D_isCompact h0D
  refine hP.of_isClosed_subset ?_ ?_
  · rw [← isSeqClosed_iff_isClosed]
    intro q_seq q₀ hmem hlim
    have hex : ∀ k, ∃ p ∈ A, q_seq k ∈ activeFace2D D p := fun k => by
      obtain ⟨p, hp, hq⟩ := mem_iUnion₂.mp (hmem k); exact ⟨p, hp, hq⟩
    choose p_seq hpA hq_act using hex
    obtain ⟨p₀, hp₀A, φ, hφ_strict, hp_lim⟩ := hA.tendsto_subseq hpA
    have hq_lim : Tendsto (q_seq ∘ φ) atTop (𝓝 q₀) := hlim.comp hφ_strict.tendsto_atTop
    have hq₀P : ∀ z ∈ D, inner ℝ q₀ z ≤ 1 := fun z hz =>
      le_of_tendsto (hq_lim.inner tendsto_const_nhds) (Eventually.of_forall fun k => (hq_act (φ k)).1 z hz)
    have hconst : Tendsto (fun k => inner ℝ (q_seq (φ k)) (p_seq (φ k))) atTop (𝓝 1) := by
      have hfun : (fun k => inner ℝ (q_seq (φ k)) (p_seq (φ k))) = fun _ => (1 : ℝ) :=
        funext fun k => (hq_act (φ k)).2
      rw [hfun]; exact tendsto_const_nhds
    have hq₀p₀ : inner ℝ q₀ p₀ = 1 := tendsto_nhds_unique (hq_lim.inner hp_lim) hconst
    exact mem_biUnion hp₀A ⟨hq₀P, hq₀p₀⟩
  · rintro q hq; rw [mem_iUnion₂] at hq
    obtain ⟨_, _, hqP, _⟩ := hq; exact hqP

/-- The set of points in `frontier D` illuminated by `v` is open in `frontier D` (as a closed complement). -/
lemma isClosed_not_illum2D {w : R3} {D : Set (Perp w)}
    (_hD_comp : IsCompact D) (h0D : (0 : Perp w) ∈ interior D) (v : Perp w) :
    IsClosed {p ∈ frontier D | ¬ Illum2D D v p} := by
  by_cases hv : v = 0
  · subst hv
    have heq : {p ∈ frontier D | ¬ Illum2D D 0 p} = frontier D := by
      ext p; simp [Illum2D]
    rw [heq]; exact isClosed_frontier
  · rw [← isSeqClosed_iff_isClosed]
    intro p_seq p₀ hmem hlim
    have hp₀_fr : p₀ ∈ frontier D := isClosed_frontier.mem_of_tendsto hlim (Eventually.of_forall fun k => (hmem k).1)
    have hex : ∀ k, ∃ q ∈ activeFace2D D (p_seq k), 0 ≤ inner ℝ q v := fun k => by
      have hk := (hmem k).2
      unfold Illum2D at hk; push Not at hk
      exact hk hv
    choose q_seq hq_act hq_ge using hex
    obtain ⟨q₀, hq₀P, φ, hφ_strict, hq_lim⟩ := (polar2D_isCompact h0D).tendsto_subseq (fun k => (hq_act k).1)
    have hp_lim : Tendsto (p_seq ∘ φ) atTop (𝓝 p₀) := hlim.comp hφ_strict.tendsto_atTop
    have hconst : Tendsto (fun k => inner ℝ (q_seq (φ k)) (p_seq (φ k))) atTop (𝓝 1) := by
      have hfun : (fun k => inner ℝ (q_seq (φ k)) (p_seq (φ k))) = fun _ => (1 : ℝ) :=
        funext fun k => (hq_act (φ k)).2
      rw [hfun]; exact tendsto_const_nhds
    have hq₀p₀ : inner ℝ q₀ p₀ = 1 := tendsto_nhds_unique (hq_lim.inner hp_lim) hconst
    have hq₀v : 0 ≤ inner ℝ q₀ v :=
      ge_of_tendsto (hq_lim.inner tendsto_const_nhds) (Eventually.of_forall fun k => hq_ge (φ k))
    refine ⟨hp₀_fr, fun hill => ?_⟩
    linarith [hill.2 q₀ ⟨hq₀P, hq₀p₀⟩]

/-- Compact tilting lemma in 2D: if every `q ∈ F` (compact) satisfies `⟨q, u⟩ ≤ 0` and
`⟨q, u⟩ = 0 → ⟨q, d⟩ < 0`, then `∃ ε > 0, ∀ q ∈ F, ⟨q, u + ε • d⟩ < 0`. -/
lemma compact_tilt_neg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Set E} (hF : IsCompact F) {u d : E}
    (hle : ∀ q ∈ F, inner ℝ q u ≤ 0)
    (hstrict : ∀ q ∈ F, inner ℝ q u = 0 → inner ℝ q d < 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q ∈ F, inner ℝ q (u + ε • d) < 0 := by
  let F_pos : Set E := F ∩ {q : E | 0 ≤ inner ℝ q d}
  have hF_pos_comp : IsCompact F_pos :=
    hF.inter_right (isClosed_le continuous_const (continuous_id.inner continuous_const))
  by_cases hne : F_pos.Nonempty
  · obtain ⟨q₁, hq₁, hq₁_max⟩ := hF_pos_comp.exists_isMaxOn hne
      (show Continuous (fun q : E => inner ℝ q u) from continuous_id.inner continuous_const).continuousOn
    obtain ⟨q₂, hq₂, hq₂_max⟩ := hF_pos_comp.exists_isMaxOn hne
      (show Continuous (fun q : E => inner ℝ q d) from continuous_id.inner continuous_const).continuousOn
    have hu1_lt : inner ℝ q₁ u < 0 := by
      apply lt_of_le_of_ne (hle q₁ hq₁.1)
      intro heq
      have := hstrict q₁ hq₁.1 heq
      have : 0 ≤ inner ℝ q₁ d := hq₁.2
      linarith
    let m : ℝ := -inner ℝ q₁ u
    let M : ℝ := inner ℝ q₂ d
    have hm : 0 < m := by dsimp only [m]; linarith
    have hM : 0 ≤ M := hq₂.2
    let ε : ℝ := m / (2 * (M + 1))
    have hε : 0 < ε := by dsimp only [ε]; positivity
    refine ⟨ε, hε, fun q hq => ?_⟩
    rw [inner_add_right, real_inner_smul_right]
    by_cases hqd : 0 ≤ inner ℝ q d
    · have hq_in : q ∈ F_pos := ⟨hq, hqd⟩
      have h1_raw : inner ℝ q u ≤ inner ℝ q₁ u := hq₁_max hq_in
      have h1 : inner ℝ q u ≤ -m := by dsimp only [m]; linarith
      have h2 : inner ℝ q d ≤ M := hq₂_max hq_in
      have hmul : ε * inner ℝ q d ≤ ε * M := mul_le_mul_of_nonneg_left h2 hε.le
      have hlt : ε * M < m / 2 := by
        dsimp only [ε]
        have hden : 0 < 2 * (M + 1) := by positivity
        rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
        nlinarith
      linarith
    · push Not at hqd
      have h1 : inner ℝ q u ≤ 0 := hle q hq
      have h2 : ε * inner ℝ q d < 0 := mul_neg_of_pos_of_neg hε hqd
      linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, zero_lt_one, fun q hq => ?_⟩
    rw [inner_add_right, one_smul]
    have hqd : inner ℝ q d < 0 := by
      by_contra hge; push Not at hge
      have : q ∈ F_pos := ⟨hq, hge⟩
      rw [hne] at this; exact this
    linarith [hle q hq]

/-- Closedness of one lateral side `{p ∈ W | ∀ q ∈ F_p(D), ⟨q, u_dir⟩ ≤ 0}` in the 2D Levi proof. -/
private lemma isClosed_W_side {w : S2} {D W : Set (Perp w.1)}
    (hD_comp : IsCompact D) (hD_conv : Convex ℝ D) (h0D : (0 : Perp w.1) ∈ interior D)
    (hW_closed : IsClosed W) (hW_fr : W ⊆ frontier D)
    {v_mid u_dir a_other b_end : Perp w.1} {m : ℝ}
    (hm_pos : 0 < m) (hvmid_sq : 0 < ‖v_mid‖ ^ 2)
    (horth_exp : ∀ q : Perp w.1,
      q = (inner ℝ v_mid q / ‖v_mid‖ ^ 2) • v_mid + (inner ℝ u_dir q / ‖v_mid‖ ^ 2) • u_dir)
    (hmax_opp : ∀ z ∈ D, inner ℝ (-v_mid) z ≤ m)
    (ha_D : a_other ∈ D) (ha_opp : inner ℝ (-v_mid) a_other = m)
    (hb_ne : a_other ≠ b_end) (hu_lt : inner ℝ u_dir a_other < inner ℝ u_dir b_end)
    (hW_union_side : ∀ p ∈ W,
      (∀ q ∈ activeFace2D D p, inner ℝ q u_dir ≤ 0) ∨
      (∀ q ∈ activeFace2D D p, 0 ≤ inner ℝ q u_dir))
    (hW_E_ab : ∀ p ∈ W, p ∈ D → inner ℝ (-v_mid) p = m → p = a_other ∨ p = b_end)
    (ha_in_side : ∀ q ∈ activeFace2D D a_other, inner ℝ q u_dir ≤ 0)
    (hzero_opp : ∀ p ∈ W, ∀ q ∈ activeFace2D D p, inner ℝ q u_dir = 0 →
      inner ℝ (-v_mid) p = m ∧ q = m⁻¹ • (-v_mid)) :
    IsClosed {p ∈ W | ∀ q ∈ activeFace2D D p, inner ℝ q u_dir ≤ 0} := by
  rw [← isSeqClosed_iff_isClosed]
  intro p_seq p₀ hmem hlim
  have hp₀W : p₀ ∈ W := hW_closed.mem_of_tendsto hlim (Eventually.of_forall fun k => (hmem k).1)
  by_contra hnot
  have hp₀_pos : ∀ q ∈ activeFace2D D p₀, 0 ≤ inner ℝ q u_dir :=
    (hW_union_side p₀ hp₀W).resolve_left (fun h => hnot ⟨hp₀W, h⟩)
  have hex_q : ∀ k, ∃ q ∈ activeFace2D D (p_seq k), True := fun k => by
    obtain ⟨q, hq⟩ := activeFace2D_nonempty hD_comp hD_conv h0D (hW_fr (hmem k).1)
    exact ⟨q, hq, trivial⟩
  choose q_seq hq_act _ using hex_q
  obtain ⟨q₀, hq₀P, φ, hφ_strict, hq_lim⟩ := (polar2D_isCompact h0D).tendsto_subseq (fun k => (hq_act k).1)
  have hp_lim : Tendsto (p_seq ∘ φ) atTop (𝓝 p₀) := hlim.comp hφ_strict.tendsto_atTop
  have hconst : Tendsto (fun k => inner ℝ (q_seq (φ k)) (p_seq (φ k))) atTop (𝓝 1) := by
    have hfun : (fun k => inner ℝ (q_seq (φ k)) (p_seq (φ k))) = fun _ => (1 : ℝ) :=
      funext fun k => (hq_act (φ k)).2
    rw [hfun]; exact tendsto_const_nhds
  have hq₀p₀ : inner ℝ q₀ p₀ = 1 := tendsto_nhds_unique (hq_lim.inner hp_lim) hconst
  have hq₀_face : q₀ ∈ activeFace2D D p₀ := ⟨hq₀P, hq₀p₀⟩
  have hq₀_le : inner ℝ q₀ u_dir ≤ 0 :=
    le_of_tendsto (hq_lim.inner tendsto_const_nhds)
      (Eventually.of_forall fun k => (hmem (φ k)).2 (q_seq (φ k)) (hq_act (φ k)))
  have hq₀_eq0 : inner ℝ q₀ u_dir = 0 := le_antisymm hq₀_le (hp₀_pos q₀ hq₀_face)
  obtain ⟨hp₀_opp, hq₀_eq⟩ := hzero_opp p₀ hp₀W q₀ hq₀_face hq₀_eq0
  have hp₀D : p₀ ∈ D := (hD_comp.isClosed.frontier_eq ▸ hW_fr hp₀W).1
  have hp₀_b : p₀ = b_end := by
    rcases hW_E_ab p₀ hp₀W hp₀D hp₀_opp with rfl | rfl
    · exact (hnot ⟨hp₀W, ha_in_side⟩).elim
    · rfl
  rw [hp₀_b] at hp_lim hnot
  have hlim_alpha : Tendsto (fun k => inner ℝ (-v_mid) (q_seq (φ k))) atTop (𝓝 (m⁻¹ * ‖v_mid‖ ^ 2)) := by
    have h1 := (tendsto_const_nhds (x := -v_mid)).inner (𝕜 := ℝ) hq_lim
    have h2 : inner ℝ (-v_mid) q₀ = m⁻¹ * ‖v_mid‖ ^ 2 := by
      rw [hq₀_eq, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_neg]
    rwa [h2] at h1
  have hlim_u : Tendsto (fun k => inner ℝ u_dir (a_other - p_seq (φ k))) atTop
      (𝓝 (inner ℝ u_dir (a_other - b_end))) :=
    (tendsto_const_nhds (x := u_dir)).inner (𝕜 := ℝ) (tendsto_const_nhds.sub hp_lim)
  have hlim_dist : Tendsto (fun k => dist (p_seq (φ k)) b_end) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hp_lim
  have hev1 : ∀ᶠ k in atTop, 0 < inner ℝ (-v_mid) (q_seq (φ k)) :=
    hlim_alpha.eventually (Ioi_mem_nhds (by positivity))
  have hev2 : ∀ᶠ k in atTop, inner ℝ u_dir (a_other - p_seq (φ k)) < 0 :=
    hlim_u.eventually (Iio_mem_nhds (by rw [inner_sub_right]; linarith))
  have hev3 : ∀ᶠ k in atTop, p_seq (φ k) ≠ a_other := by
    have hda : 0 < dist a_other b_end := dist_pos.mpr hb_ne
    filter_upwards [hlim_dist.eventually (Iio_mem_nhds hda)] with k hk heq
    rw [heq] at hk; linarith
  obtain ⟨k, hk1, hk2, hk3⟩ := (hev1.and (hev2.and hev3)).exists
  have hpk_ne_b : p_seq (φ k) ≠ b_end := fun heq => hnot (heq ▸ hmem (φ k))
  have hpkD : p_seq (φ k) ∈ D := (hD_comp.isClosed.frontier_eq ▸ hW_fr (hmem (φ k)).1).1
  have hpk_lt_m : inner ℝ (-v_mid) (p_seq (φ k)) < m := by
    apply lt_of_le_of_ne (hmax_opp _ hpkD)
    intro heq
    rcases hW_E_ab (p_seq (φ k)) (hmem (φ k)).1 hpkD heq with h | h
    · exact hk3 h
    · exact hpk_ne_b h
  have hle0 : inner ℝ (q_seq (φ k)) (a_other - p_seq (φ k)) ≤ 0 := by
    rw [inner_sub_right, (hq_act (φ k)).2]; linarith [(hq_act (φ k)).1 a_other ha_D]
  have hcalc : inner ℝ (q_seq (φ k)) (a_other - p_seq (φ k)) =
      (inner ℝ (-v_mid) (q_seq (φ k)) / ‖v_mid‖ ^ 2) * (m - inner ℝ (-v_mid) (p_seq (φ k))) +
      (inner ℝ (q_seq (φ k)) u_dir / ‖v_mid‖ ^ 2) * inner ℝ u_dir (a_other - p_seq (φ k)) := by
    conv_lhs => rw [horth_exp (q_seq (φ k))]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_sub_right]
    have h1 : inner ℝ v_mid (q_seq (φ k)) = -inner ℝ (-v_mid) (q_seq (φ k)) := by
      rw [inner_neg_left]; ring
    have h2 : inner ℝ v_mid a_other = -m := by rw [inner_neg_left] at ha_opp; linarith
    have h3 : inner ℝ v_mid (p_seq (φ k)) = -inner ℝ (-v_mid) (p_seq (φ k)) := by
      rw [inner_neg_left]; ring
    have h4 : inner ℝ u_dir (q_seq (φ k)) = inner ℝ (q_seq (φ k)) u_dir := real_inner_comm _ _
    rw [h1, h2, h3, h4]; ring
  have hterm1 : 0 < (inner ℝ (-v_mid) (q_seq (φ k)) / ‖v_mid‖ ^ 2) *
      (m - inner ℝ (-v_mid) (p_seq (φ k))) :=
    mul_pos (div_pos hk1 hvmid_sq) (by linarith)
  have hqu_le : inner ℝ (q_seq (φ k)) u_dir ≤ 0 := (hmem (φ k)).2 (q_seq (φ k)) (hq_act (φ k))
  have hterm2 : 0 ≤ (inner ℝ (q_seq (φ k)) u_dir / ‖v_mid‖ ^ 2) * inner ℝ u_dir (a_other - p_seq (φ k)) :=
    mul_nonneg_of_nonpos_of_nonpos (div_nonpos_of_nonpos_of_nonneg hqu_le hvmid_sq.le) hk2.le
  linarith

/-- Subcase 2b of the asymmetric 2D Levi 4-direction illumination theorem: opposite face `E_opp`
is a nondegenerate segment `[a, b]` (`a ≠ b`). -/
private lemma four_dir_illuminate_2d_segment {w : S2} {D : Set (Perp w.1)}
    (hD_comp : IsCompact D) (hD_conv : Convex ℝ D) (h0D : (0 : Perp w.1) ∈ interior D)
    {p₁ v_mid u₂ a b : Perp w.1} {m : ℝ}
    (hp₁_ne : p₁ ≠ 0) (hvmid_ne : v_mid ≠ 0) (hu₂_ne : u₂ ≠ 0)
    (hm_pos : 0 < m) (hvmid_sq : 0 < ‖v_mid‖ ^ 2)
    (hvmid_p₁ : inner ℝ v_mid p₁ = 1) (hv_u₂ : inner ℝ v_mid u₂ = 0)
    (horth_v : ∀ z : Perp w.1,
      z = (inner ℝ v_mid z / ‖v_mid‖ ^ 2) • v_mid + (inner ℝ u₂ z / ‖v_mid‖ ^ 2) • u₂)
    (hmax_opp : ∀ z ∈ D, inner ℝ (-v_mid) z ≤ m)
    (haD : a ∈ D) (ha_opp : inner ℝ (-v_mid) a = m)
    (hbD : b ∈ D) (hb_opp : inner ℝ (-v_mid) b = m)
    (ha_min : ∀ z ∈ D, inner ℝ (-v_mid) z = m → inner ℝ u₂ a ≤ inner ℝ u₂ z)
    (hb_max : ∀ z ∈ D, inner ℝ (-v_mid) z = m → inner ℝ u₂ z ≤ inner ℝ u₂ b)
    (hab_eq : a ≠ b)
    (hzero_class : ∀ p ∈ frontier D, ∀ q ∈ activeFace2D D p, inner ℝ q u₂ = 0 →
      p = p₁ ∨ (p ∈ D ∧ inner ℝ (-v_mid) p = m ∧ q = m⁻¹ • (-v_mid)))
    (hsign_u2 : ∀ p ∈ frontier D, (∀ q ∈ activeFace2D D p, inner ℝ q u₂ ≠ 0) →
      Illum2D D u₂ p ∨ Illum2D D (-u₂) p) :
    ∃ v : Fin 4 → Perp w.1, (∀ i, v i ≠ 0) ∧
      ∀ p ∈ frontier D, ∃ i : Fin 4, Illum2D D (v i) p := by
  let q_opp : Perp w.1 := m⁻¹ • (-v_mid)
  have hq_opp_face : ∀ p ∈ D, inner ℝ (-v_mid) p = m → q_opp ∈ activeFace2D D p := fun p _ hpm => by
    refine ⟨fun z hz => ?_, ?_⟩
    · dsimp only [q_opp]; rw [real_inner_smul_left]
      calc m⁻¹ * inner ℝ (-v_mid) z ≤ m⁻¹ * m := mul_le_mul_of_nonneg_left (hmax_opp z hz) (inv_nonneg.mpr hm_pos.le)
        _ = 1 := inv_mul_cancel₀ hm_pos.ne'
    · dsimp only [q_opp]; rw [real_inner_smul_left, hpm, inv_mul_cancel₀ hm_pos.ne']
  have hu2_lt : inner ℝ u₂ a < inner ℝ u₂ b := by
    apply lt_of_le_of_ne (ha_min b hbD hb_opp)
    intro heq; apply hab_eq
    have hv_eq : inner ℝ v_mid a = inner ℝ v_mid b := by rw [inner_neg_left] at ha_opp hb_opp; linarith
    rw [horth_v a, horth_v b, hv_eq, heq]
  have hba_eq : b - a = ((inner ℝ u₂ b - inner ℝ u₂ a) / ‖v_mid‖ ^ 2) • u₂ := by
    have h := horth_v (b - a)
    have hv0 : inner ℝ v_mid (b - a) = 0 := by
      rw [inner_sub_right]; rw [inner_neg_left] at ha_opp hb_opp; linarith
    rw [hv0, zero_div, zero_smul, zero_add, inner_sub_right] at h; exact h
  have hc_pos : 0 < (inner ℝ u₂ b - inner ℝ u₂ a) / ‖v_mid‖ ^ 2 := by positivity
  let d₁ : Perp w.1 := -p₁
  let d₂ : Perp w.1 := v_mid
  have hE_open_illum : ∀ p ∈ D, inner ℝ (-v_mid) p = m → p ≠ a → p ≠ b → Illum2D D d₂ p := by
    intro p hpD hp_opp hpa hpb
    have hlt_a : inner ℝ u₂ a < inner ℝ u₂ p := by
      apply lt_of_le_of_ne (ha_min p hpD hp_opp)
      intro heq; apply hpa
      have hv_eq : inner ℝ v_mid p = inner ℝ v_mid a := by rw [inner_neg_left] at hp_opp ha_opp; linarith
      rw [horth_v p, horth_v a, hv_eq, heq]
    have hlt_b : inner ℝ u₂ p < inner ℝ u₂ b := by
      apply lt_of_le_of_ne (hb_max p hpD hp_opp)
      intro heq; apply hpb
      have hv_eq : inner ℝ v_mid p = inner ℝ v_mid b := by rw [inner_neg_left] at hp_opp hb_opp; linarith
      rw [horth_v p, horth_v b, hv_eq, heq]
    let t : ℝ := (inner ℝ u₂ p - inner ℝ u₂ a) / (inner ℝ u₂ b - inner ℝ u₂ a)
    have ht0 : 0 < t := div_pos (by linarith) (by linarith)
    have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hp_seg : p = (1 - t) • a + t • b := by
      rw [horth_v p, horth_v ((1 - t) • a + t • b)]
      have hv_p : inner ℝ v_mid p = -m := by rw [inner_neg_left] at hp_opp; linarith
      have hv_a : inner ℝ v_mid a = -m := by rw [inner_neg_left] at ha_opp; linarith
      have hv_b : inner ℝ v_mid b = -m := by rw [inner_neg_left] at hb_opp; linarith
      have hv_ab : inner ℝ v_mid ((1 - t) • a + t • b) = -m := by
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hv_a, hv_b]; ring
      have hu_ab : inner ℝ u₂ ((1 - t) • a + t • b) = inner ℝ u₂ p := by
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
        have hden_ne : inner ℝ u₂ b - inner ℝ u₂ a ≠ 0 := by linarith
        dsimp only [t]; field_simp [hden_ne]; ring
      rw [hv_p, hv_ab, hu_ab]
    refine ⟨hvmid_ne, fun q hq => ?_⟩
    have hcomb : (1 - t) * inner ℝ q a + t * inner ℝ q b = 1 := by
      have h1 := hq.2
      rwa [hp_seg, inner_add_right, real_inner_smul_right, real_inner_smul_right] at h1
    have hqa : inner ℝ q a = 1 := by
      by_contra hne
      have h1 : (1 - t) * inner ℝ q a < (1 - t) * 1 := mul_lt_mul_of_pos_left (lt_of_le_of_ne (hq.1 a haD) hne) (by linarith)
      have h2 : t * inner ℝ q b ≤ t * 1 := mul_le_mul_of_nonneg_left (hq.1 b hbD) ht0.le
      linarith
    have hqb : inner ℝ q b = 1 := by
      by_contra hne
      have h1 : (1 - t) * inner ℝ q a ≤ (1 - t) * 1 := mul_le_mul_of_nonneg_left (hq.1 a haD) (by linarith)
      have h2 : t * inner ℝ q b < t * 1 := mul_lt_mul_of_pos_left (lt_of_le_of_ne (hq.1 b hbD) hne) ht0
      linarith
    have hqu : inner ℝ q u₂ = 0 := by
      have h0 : inner ℝ q (b - a) = 0 := by rw [inner_sub_right, hqb, hqa, sub_self]
      rw [hba_eq, real_inner_smul_right] at h0
      exact (mul_eq_zero.mp h0).resolve_left hc_pos.ne'
    have hp_fr : p ∈ frontier D := by
      rw [hD_comp.isClosed.frontier_eq]
      refine ⟨hpD, fun hp_int => ?_⟩
      have hqop := hq_opp_face p hpD hp_opp
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp_int)
      have hqn : 0 < ‖q_opp‖ := norm_pos_iff.mpr (fun h0 => by
        have := hqop.2; rw [h0, inner_zero_left] at this; norm_num at this)
      have hmem : p + (r / (2 * ‖q_opp‖)) • q_opp ∈ D := by
        apply hball
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
        have : r / (2 * ‖q_opp‖) * ‖q_opp‖ = r / 2 := by field_simp [hqn.ne']
        linarith
      have hle := hqop.1 _ hmem
      rw [inner_add_right, hqop.2, real_inner_smul_right, real_inner_self_eq_norm_sq] at hle
      have : 0 < r / (2 * ‖q_opp‖) * ‖q_opp‖ ^ 2 := by positivity
      linarith
    rcases hzero_class p hp_fr q hq hqu with rfl | ⟨_, _, rfl⟩
    · rw [inner_neg_left, hvmid_p₁] at hp_opp; linarith
    · dsimp only [d₂]
      rw [real_inner_smul_left, inner_neg_left, real_inner_self_eq_norm_sq]
      have : 0 < m⁻¹ * ‖v_mid‖ ^ 2 := by positivity
      linarith
  let W : Set (Perp w.1) := {p ∈ frontier D | ¬ Illum2D D d₁ p ∧ ¬ Illum2D D d₂ p}
  have hW_closed : IsClosed W := by
    have heq : W = {p ∈ frontier D | ¬ Illum2D D d₁ p} ∩ {p ∈ frontier D | ¬ Illum2D D d₂ p} := by
      ext p; simp only [W, mem_inter_iff, mem_ofPred_eq]; tauto
    rw [heq]; exact (isClosed_not_illum2D hD_comp h0D d₁).inter (isClosed_not_illum2D hD_comp h0D d₂)
  have hfr_compD : IsCompact (frontier D) :=
    hD_comp.of_isClosed_subset isClosed_frontier (fun p hp => (hD_comp.isClosed.frontier_eq ▸ hp).1)
  have hW_comp : IsCompact W := hfr_compD.of_isClosed_subset hW_closed (fun p hp => hp.1)
  have hW_ne_p1 : ∀ p ∈ W, p ≠ p₁ := fun p hp h => by
    apply hp.2.1; subst h; exact ⟨neg_ne_zero.mpr hp₁_ne, fun q hq => by simp [d₁, inner_neg_right, hq.2]⟩
  have hW_E_ab : ∀ p ∈ W, p ∈ D → inner ℝ (-v_mid) p = m → p = a ∨ p = b := fun p hp hpD hpm => by
    by_contra h; push Not at h; exact hp.2.2 (hE_open_illum p hpD hpm h.1 h.2)
  let W_neg : Set (Perp w.1) := {p ∈ W | ∀ q ∈ activeFace2D D p, inner ℝ q u₂ ≤ 0}
  let W_pos : Set (Perp w.1) := {p ∈ W | ∀ q ∈ activeFace2D D p, 0 ≤ inner ℝ q u₂}
  have ha_side : ∀ q ∈ activeFace2D D a, inner ℝ q u₂ ≤ 0 := fun q hq => by
    have hle : inner ℝ q (b - a) ≤ 0 := by rw [inner_sub_right, hq.2]; linarith [hq.1 b hbD]
    rw [hba_eq, real_inner_smul_right] at hle
    exact nonpos_of_mul_nonpos_right hle hc_pos
  have hb_side : ∀ q ∈ activeFace2D D b, 0 ≤ inner ℝ q u₂ := fun q hq => by
    have hge : 0 ≤ inner ℝ q (b - a) := by rw [inner_sub_right, hq.2]; linarith [hq.1 a haD]
    rw [hba_eq, real_inner_smul_right] at hge
    exact nonneg_of_mul_nonneg_right hge hc_pos
  have hW_union : W ⊆ W_neg ∪ W_pos := by
    intro p hp
    have hpD : p ∈ D := (hD_comp.isClosed.frontier_eq ▸ hp.1).1
    by_cases hpm : inner ℝ (-v_mid) p = m
    · rcases hW_E_ab p hp hpD hpm with hpa | hpb
      · left; exact ⟨hp, hpa ▸ ha_side⟩
      · right; exact ⟨hp, hpb ▸ hb_side⟩
    · have hne0 : ∀ q ∈ activeFace2D D p, inner ℝ q u₂ ≠ 0 := fun q hq h0 => by
        rcases hzero_class p hp.1 q hq h0 with rfl | ⟨_, hE, _⟩
        · exact hW_ne_p1 p hp rfl
        · exact hpm hE
      rcases hsign_u2 p hp.1 hne0 with h | h
      · left; exact ⟨hp, fun q hq => (h.2 q hq).le⟩
      · right; exact ⟨hp, fun q hq => by have := h.2 q hq; rw [inner_neg_right] at this; linarith⟩
  have hW_neg_closed : IsClosed W_neg :=
    isClosed_W_side hD_comp hD_conv h0D hW_closed (fun p hp => hp.1) hm_pos hvmid_sq
      horth_v hmax_opp haD ha_opp hab_eq hu2_lt
      (fun p hp => by rcases hW_union hp with h | h; exact Or.inl h.2; exact Or.inr h.2)
      hW_E_ab ha_side
      (fun p hp q hq h0 => by
        rcases hzero_class p hp.1 q hq h0 with rfl | ⟨_, hpm, hqeq⟩
        · exact (hW_ne_p1 p hp rfl).elim
        · exact ⟨hpm, hqeq⟩)
  have hW_pos_closed : IsClosed W_pos := by
    have heq : W_pos = {p ∈ W | ∀ q ∈ activeFace2D D p, inner ℝ q (-u₂) ≤ 0} := by
      ext p; simp only [W_pos, mem_ofPred_eq, inner_neg_right, neg_nonpos]
    rw [heq]
    exact isClosed_W_side hD_comp hD_conv h0D hW_closed (fun p hp => hp.1) hm_pos hvmid_sq
      (fun q => by
        have h := horth_v q
        rw [inner_neg_left, neg_div, neg_smul, smul_neg, neg_neg]; exact h)
      hmax_opp hbD hb_opp (Ne.symm hab_eq) (by rw [inner_neg_left, inner_neg_left]; linarith)
      (fun p hp => by
        rcases hW_union hp with h | h
        · right; intro q hq; rw [inner_neg_right]; linarith [h.2 q hq]
        · left; intro q hq; rw [inner_neg_right]; linarith [h.2 q hq])
      (fun p hp hpD hpm => (hW_E_ab p hp hpD hpm).symm)
      (fun q hq => by rw [inner_neg_right]; linarith [hb_side q hq])
      (fun p hp q hq h0 => by
        rw [inner_neg_right, neg_eq_zero] at h0
        rcases hzero_class p hp.1 q hq h0 with rfl | ⟨_, hpm, hqeq⟩
        · exact (hW_ne_p1 p hp rfl).elim
        · exact ⟨hpm, hqeq⟩)
  have hFneg_comp : IsCompact (⋃ p ∈ W_neg, activeFace2D D p) :=
    activeFace2DUnion_isCompact h0D (hW_comp.of_isClosed_subset hW_neg_closed (fun p hp => hp.1))
  have hFpos_comp : IsCompact (⋃ p ∈ W_pos, activeFace2D D p) :=
    activeFace2DUnion_isCompact h0D (hW_comp.of_isClosed_subset hW_pos_closed (fun p hp => hp.1))
  obtain ⟨ε₁, _, hneg_tilt⟩ := compact_tilt_neg hFneg_comp (u := u₂) (d := v_mid)
    (fun q hq => by obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.mp hq; exact hp.2 q hqp)
    (fun q hq h0 => by
      obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.mp hq
      rcases hzero_class p hp.1.1 q hqp h0 with rfl | ⟨_, _, rfl⟩
      · exact (hW_ne_p1 p hp.1 rfl).elim
      · rw [real_inner_smul_left, inner_neg_left, real_inner_self_eq_norm_sq]
        have hpos : 0 < m⁻¹ * ‖v_mid‖ ^ 2 := by positivity
        linarith)
  obtain ⟨ε₂, _, hpos_tilt⟩ := compact_tilt_neg hFpos_comp (u := -u₂) (d := v_mid)
    (fun q hq => by
      obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.mp hq
      rw [inner_neg_right]; linarith [hp.2 q hqp])
    (fun q hq h0 => by
      obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.mp hq
      rw [inner_neg_right, neg_eq_zero] at h0
      rcases hzero_class p hp.1.1 q hqp h0 with rfl | ⟨_, _, rfl⟩
      · exact (hW_ne_p1 p hp.1 rfl).elim
      · rw [real_inner_smul_left, inner_neg_left, real_inner_self_eq_norm_sq]
        have hpos : 0 < m⁻¹ * ‖v_mid‖ ^ 2 := by positivity
        linarith)
  let d₃ : Perp w.1 := u₂ + ε₁ • v_mid
  let d₄ : Perp w.1 := -u₂ + ε₂ • v_mid
  have hu₂_v : inner ℝ u₂ v_mid = 0 := by rw [real_inner_comm]; exact hv_u₂
  have hd₃_ne : d₃ ≠ 0 := fun h0 => by
    have := congrArg (inner ℝ u₂) h0
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hu₂_v, mul_zero, add_zero, inner_zero_right] at this
    have hpos : 0 < ‖u₂‖ ^ 2 := by positivity
    linarith
  have hd₄_ne : d₄ ≠ 0 := fun h0 => by
    have := congrArg (inner ℝ u₂) h0
    rw [inner_add_right, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hu₂_v, mul_zero, add_zero, inner_zero_right] at this
    have hpos : 0 < ‖u₂‖ ^ 2 := by positivity
    linarith
  refine ⟨![d₁, d₂, d₃, d₄], ?_, ?_⟩
  · intro i; fin_cases i
    · exact neg_ne_zero.mpr hp₁_ne
    · exact hvmid_ne
    · exact hd₃_ne
    · exact hd₄_ne
  · intro p hp_fr
    by_cases h1 : Illum2D D d₁ p
    · exact ⟨0, h1⟩
    · by_cases h2 : Illum2D D d₂ p
      · exact ⟨1, h2⟩
      · rcases hW_union ⟨hp_fr, h1, h2⟩ with hp_neg | hp_pos
        · exact ⟨2, hd₃_ne, fun q hq => hneg_tilt q (mem_biUnion hp_neg hq)⟩
        · exact ⟨3, hd₄_ne, fun q hq => hpos_tilt q (mem_biUnion hp_pos hq)⟩

/-- **Asymmetric 2D Levi 4-Direction Illumination**: Every compact convex body `D ⊂ w⊥` with
`0 ∈ int(D)` (NO central symmetry assumed!) is illuminated by 4 nonzero directions in `w⊥`. -/
theorem four_dir_illuminate_2d {w : S2} {D : Set (Perp w.1)}
    (hD_comp : IsCompact D) (hD_conv : Convex ℝ D) (h0D : (0 : Perp w.1) ∈ interior D)
    {e1 e2 : Perp w.1} (horth : IsOrthonormalPair e1 e2) :
    ∃ v : Fin 4 → Perp w.1, (∀ i, v i ≠ 0) ∧
      ∀ p ∈ frontier D, ∃ i : Fin 4, Illum2D D (v i) p := by
  have he1_ne : e1 ≠ 0 := fun h => by have := horth.1; rw [h, norm_zero] at this; norm_num at this
  have he2_ne : e2 ≠ 0 := fun h => by have := horth.2.1; rw [h, norm_zero] at this; norm_num at this
  have horth21 : inner ℝ e2 e1 = 0 := by rw [real_inner_comm, horth.2.2]
  have hfin2 : Module.finrank ℝ (Perp w.1) = 2 := SegmentFreeAux.finrank_perp_eq_two w
  -- Orthonormal basis expansion in `Perp w.1`
  have hexpand : ∀ z : Perp w.1, z = inner ℝ e1 z • e1 + inner ℝ e2 z • e2 := by
    intro z
    have hli : LinearIndependent ℝ ![e1, e2] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h1 := congrArg (inner ℝ e1) hg
      have h2 := congrArg (inner ℝ e2) hg
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        horth.1, horth.2.1, horth.2.2, horth21, inner_zero_right] at h1 h2
      intro i; match i with | 0 => linarith | 1 => linarith
    have hspan : Submodule.span ℝ (Set.range ![e1, e2]) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hli, Fintype.card_fin, hfin2])
    have hmem : z ∈ Submodule.span ℝ (Set.range ![e1, e2]) := hspan ▸ Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hc1 : c 0 = inner ℝ e1 z := by
      have h := congrArg (inner ℝ e1) hc
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        horth.1, horth.2.2] at h; linarith
    have hc2 : c 1 = inner ℝ e2 z := by
      have h := congrArg (inner ℝ e2) hc
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        horth.2.1, horth21] at h; linarith
    have hsum : c 0 • e1 + c 1 • e2 = z := by
      simpa [Fin.sum_univ_two] using hc
    rw [← hc1, ← hc2]; exact hsum.symm
  let rot : Perp w.1 → Perp w.1 := fun z => (-inner ℝ e2 z) • e1 + (inner ℝ e1 z) • e2
  have hrot_e1 : ∀ z : Perp w.1, inner ℝ e1 (rot z) = -inner ℝ e2 z := fun z => by
    dsimp only [rot]; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, horth.1, horth.2.2]; ring
  have hrot_e2 : ∀ z : Perp w.1, inner ℝ e2 (rot z) = inner ℝ e1 z := fun z => by
    dsimp only [rot]; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, horth.2.1, horth21]; ring
  have hnorm_sq_exp : ∀ z : Perp w.1, ‖z‖ ^ 2 = (inner ℝ e1 z) ^ 2 + (inner ℝ e2 z) ^ 2 := fun z => by
    rw [← real_inner_self_eq_norm_sq]
    nth_rw 1 [hexpand z]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]; ring
  have hrot_orth : ∀ z : Perp w.1, inner ℝ z (rot z) = 0 := fun z => by
    nth_rw 1 [hexpand z]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hrot_e1 z, hrot_e2 z]; ring
  have hrot_norm_sq : ∀ z : Perp w.1, ‖rot z‖ ^ 2 = ‖z‖ ^ 2 := fun z => by
    rw [hnorm_sq_exp (rot z), hnorm_sq_exp z, hrot_e1 z, hrot_e2 z]; ring
  have hrot_ne : ∀ z : Perp w.1, z ≠ 0 → rot z ≠ 0 := fun z hz h0 => by
    have hsq := hrot_norm_sq z; rw [h0, norm_zero] at hsq
    have : ‖z‖ = 0 := by nlinarith [norm_nonneg z]
    exact hz (norm_eq_zero.mp this)
  have horth_basis : ∀ (v z : Perp w.1), v ≠ 0 →
      z = (inner ℝ v z / ‖v‖ ^ 2) • v + (inner ℝ (rot v) z / ‖v‖ ^ 2) • rot v := by
    intro v z hv
    have hvsq : ‖v‖ ^ 2 ≠ 0 := by positivity
    have hdiff_zero : ∀ a : Perp w.1, inner ℝ v a = 0 → inner ℝ (rot v) a = 0 → a = 0 := by
      intro a ha1 ha2
      have h1 : inner ℝ e1 v * inner ℝ e1 a + inner ℝ e2 v * inner ℝ e2 a = 0 := by
        nth_rw 1 [hexpand v] at ha1
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left] at ha1; linarith
      have h2 : (-inner ℝ e2 v) * inner ℝ e1 a + inner ℝ e1 v * inner ℝ e2 a = 0 := by
        dsimp only [rot] at ha2
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left] at ha2; linarith
      have hvs : inner ℝ e1 v ^ 2 + inner ℝ e2 v ^ 2 = ‖v‖ ^ 2 := (hnorm_sq_exp v).symm
      have he1a : inner ℝ e1 a = 0 := by
        have : (inner ℝ e1 v ^ 2 + inner ℝ e2 v ^ 2) * inner ℝ e1 a = 0 := by
          linear_combination inner ℝ e1 v * h1 - inner ℝ e2 v * h2
        rw [hvs] at this; exact (mul_eq_zero.mp this).resolve_left hvsq
      have he2a : inner ℝ e2 a = 0 := by
        have : (inner ℝ e1 v ^ 2 + inner ℝ e2 v ^ 2) * inner ℝ e2 a = 0 := by
          linear_combination inner ℝ e2 v * h1 + inner ℝ e1 v * h2
        rw [hvs] at this; exact (mul_eq_zero.mp this).resolve_left hvsq
      rw [hexpand a, he1a, he2a]; simp
    apply sub_eq_zero.mp
    apply hdiff_zero
    · rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hrot_orth v, mul_zero, add_zero, div_mul_cancel₀ _ hvsq, sub_self]
    · have hrot_v : inner ℝ (rot v) v = 0 := by rw [real_inner_comm]; exact hrot_orth v
      rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        hrot_v, mul_zero, zero_add,
        real_inner_self_eq_norm_sq, hrot_norm_sq v, div_mul_cancel₀ _ hvsq, sub_self]
  -- Case split: does some boundary point have two distinct supporting functionals?
  by_cases hcorner : ∃ p₁ ∈ frontier D, ∃ q₁ ∈ activeFace2D D p₁, ∃ q₂ ∈ activeFace2D D p₁, q₁ ≠ q₂
  · obtain ⟨p₁, hp₁_fr, q₁, hq₁, q₂, hq₂, hqne⟩ := hcorner
    have hp₁D : p₁ ∈ D := (hD_comp.isClosed.frontier_eq ▸ hp₁_fr).1
    have hp₁_ne : p₁ ≠ 0 := fun h => hp₁_fr.2 (h ▸ h0D)
    let v_mid : Perp w.1 := (1 / 2 : ℝ) • (q₁ + q₂)
    have hvmid_face : v_mid ∈ activeFace2D D p₁ := by
      refine ⟨fun z hz => ?_, ?_⟩
      · dsimp only [v_mid]; rw [real_inner_smul_left, inner_add_left]; linarith [hq₁.1 z hz, hq₂.1 z hz]
      · dsimp only [v_mid]; rw [real_inner_smul_left, inner_add_left, hq₁.2, hq₂.2]; ring
    have hvmid_ne : v_mid ≠ 0 := fun h => by
      have := hvmid_face.2; rw [h, inner_zero_left] at this; norm_num at this
    let u₂ : Perp w.1 := rot v_mid
    have hu₂_ne : u₂ ≠ 0 := hrot_ne v_mid hvmid_ne
    have hvmid_sq : 0 < ‖v_mid‖ ^ 2 := by positivity
    -- Uniqueness of `p₁`: `q₁ · p = 1 ∧ q₂ · p = 1 → p = p₁`
    have huniq_p₁ : ∀ p : Perp w.1, inner ℝ q₁ p = 1 → inner ℝ q₂ p = 1 → p = p₁ := by
      intro p hp1 hp2
      by_contra hne
      let d : Perp w.1 := p - p₁
      have hd_ne : d ≠ 0 := sub_ne_zero.mpr hne
      have hd1 : inner ℝ d q₁ = 0 := by rw [real_inner_comm]; simp [d, inner_sub_right, hp1, hq₁.2]
      have hd2 : inner ℝ d q₂ = 0 := by rw [real_inner_comm]; simp [d, inner_sub_right, hp2, hq₂.2]
      have hq1_eq := horth_basis d q₁ hd_ne
      have hq2_eq := horth_basis d q₂ hd_ne
      rw [hd1, zero_div, zero_smul, zero_add] at hq1_eq
      rw [hd2, zero_div, zero_smul, zero_add] at hq2_eq
      have hc1_ne : inner ℝ (rot d) q₁ / ‖d‖ ^ 2 ≠ 0 := fun h0 => by
        rw [h0, zero_smul] at hq1_eq
        have := hq₁.2; rw [hq1_eq, inner_zero_left] at this; norm_num at this
      let c := (inner ℝ (rot d) q₂ / ‖d‖ ^ 2) / (inner ℝ (rot d) q₁ / ‖d‖ ^ 2)
      have hrat : q₂ = c • q₁ := by
        conv_lhs => rw [hq2_eq]
        conv_rhs => rw [hq1_eq, smul_smul]
        congr 1; dsimp only [c]; exact (div_mul_cancel₀ _ hc1_ne).symm
      have hc1 : c = 1 := by
        have := hq₂.2; rw [hrat, real_inner_smul_left, hq₁.2, mul_one] at this; exact this
      rw [hc1, one_smul] at hrat
      exact hqne hrat.symm
    -- Opposite supporting face `E_-` maximizing `inner (-v_mid)` on `D`
    obtain ⟨p_opp, hp_oppD, hp_opp_max⟩ := hD_comp.exists_isMaxOn ⟨0, interior_subset h0D⟩
      (show Continuous (fun z : Perp w.1 => inner ℝ (-v_mid) z) from
        continuous_const.inner continuous_id).continuousOn
    let m : ℝ := inner ℝ (-v_mid) p_opp
    have hm_pos : 0 < m := by
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0D)
      have hvn : 0 < ‖v_mid‖ := norm_pos_iff.mpr hvmid_ne
      have hmem : (r / (2 * ‖v_mid‖)) • (-v_mid) ∈ D := by
        apply hball
        rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]
        have : r / (2 * ‖v_mid‖) * ‖v_mid‖ = r / 2 := by field_simp [hvn.ne']
        linarith
      have hle := hp_opp_max hmem
      change inner ℝ (-v_mid) ((r / (2 * ‖v_mid‖)) • (-v_mid)) ≤ m at hle
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_neg] at hle
      exact lt_of_lt_of_le (by positivity) hle
    let E_opp : Set (Perp w.1) := {z ∈ D | inner ℝ (-v_mid) z = m}
    have hE_comp : IsCompact E_opp :=
      hD_comp.inter_right (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
    have hE_ne : E_opp.Nonempty := ⟨p_opp, hp_oppD, rfl⟩
    let q_opp : Perp w.1 := m⁻¹ • (-v_mid)
    have hq_opp_face : ∀ p ∈ E_opp, q_opp ∈ activeFace2D D p := fun p hp => by
      refine ⟨fun z hz => ?_, ?_⟩
      · dsimp only [q_opp]; rw [real_inner_smul_left]
        calc m⁻¹ * inner ℝ (-v_mid) z ≤ m⁻¹ * m := mul_le_mul_of_nonneg_left (hp_opp_max hz) (inv_nonneg.mpr hm_pos.le)
          _ = 1 := inv_mul_cancel₀ hm_pos.ne'
      · dsimp only [q_opp]; rw [real_inner_smul_left, hp.2, inv_mul_cancel₀ hm_pos.ne']
    -- Classification of zeros of `inner q u₂`: ONLY `p = p₁` or `(p ∈ E_opp ∧ q = q_opp)`!
    have hzero_class : ∀ p ∈ frontier D, ∀ q ∈ activeFace2D D p, inner ℝ q u₂ = 0 →
        p = p₁ ∨ (p ∈ E_opp ∧ q = q_opp) := by
      intro p hp_fr q hq hqu
      have hpD : p ∈ D := (hD_comp.isClosed.frontier_eq ▸ hp_fr).1
      have hq_exp := horth_basis v_mid q hvmid_ne
      change q = (inner ℝ v_mid q / ‖v_mid‖ ^ 2) • v_mid + (inner ℝ u₂ q / ‖v_mid‖ ^ 2) • u₂ at hq_exp
      have hu2q : inner ℝ u₂ q = 0 := by rw [real_inner_comm]; exact hqu
      rw [hu2q, zero_div, zero_smul, add_zero] at hq_exp
      set lam := inner ℝ v_mid q / ‖v_mid‖ ^ 2
      have hlam_ne : lam ≠ 0 := fun h0 => by
        rw [h0, zero_smul] at hq_exp
        have := hq.2; rw [hq_exp, inner_zero_left] at this; norm_num at this
      rcases lt_or_gt_of_ne hlam_ne with hneg | hpos
      · right
        have h1 : (-lam) * inner ℝ (-v_mid) p = 1 := by
          have := hq.2; rw [hq_exp, real_inner_smul_left] at this
          rw [inner_neg_left]; linarith
        have h2 : (-lam) * m ≤ 1 := by
          have hle := hq.1 p_opp hp_oppD
          rw [hq_exp, real_inner_smul_left] at hle
          have hm_eq : inner ℝ v_mid p_opp = -m := by dsimp only [m]; rw [inner_neg_left]; ring
          rw [hm_eq] at hle; linarith
        have h3 : inner ℝ (-v_mid) p ≤ m := hp_opp_max hpD
        have hmp : inner ℝ (-v_mid) p = m := by nlinarith
        have hneg_lam : -lam = m⁻¹ := by
          apply mul_right_cancel₀ hm_pos.ne'
          rw [inv_mul_cancel₀ hm_pos.ne']; rw [hmp] at h1; exact h1
        have hlam_eq : lam = -m⁻¹ := by linarith
        refine ⟨⟨hpD, hmp⟩, ?_⟩
        rw [hq_exp, hlam_eq]; dsimp only [q_opp]
        rw [smul_neg, neg_smul]
      · left
        have h1 : lam * inner ℝ v_mid p = 1 := by
          have := hq.2; rw [hq_exp, real_inner_smul_left] at this; exact this
        have h2 : lam ≤ 1 := by
          have hle := hq.1 p₁ hp₁D
          rw [hq_exp, real_inner_smul_left, hvmid_face.2, mul_one] at hle; exact hle
        have h3 : inner ℝ v_mid p ≤ 1 := hvmid_face.1 p hpD
        have hvp : inner ℝ v_mid p = 1 := by nlinarith
        have hq1p : inner ℝ q₁ p = 1 := by
          dsimp only [v_mid] at hvp; rw [real_inner_smul_left, inner_add_left] at hvp
          linarith [hq₁.1 p hpD, hq₂.1 p hpD]
        have hq2p : inner ℝ q₂ p = 1 := by
          dsimp only [v_mid] at hvp; rw [real_inner_smul_left, inner_add_left] at hvp
          linarith [hq₁.1 p hpD, hq₂.1 p hpD]
        exact huniq_p₁ p hq1p hq2p
    -- Minimize and maximize `inner u₂` on compact `E_opp`
    obtain ⟨a, haE, ha_min⟩ := hE_comp.exists_isMinOn hE_ne
      (show Continuous (fun z : Perp w.1 => inner ℝ u₂ z) from continuous_const.inner continuous_id).continuousOn
    obtain ⟨b, hbE, hb_max⟩ := hE_comp.exists_isMaxOn hE_ne
      (show Continuous (fun z : Perp w.1 => inner ℝ u₂ z) from continuous_const.inner continuous_id).continuousOn
    have ha_ne0 : a ≠ 0 := fun h0 => by
      have := haE.2; rw [h0, inner_zero_right] at this; linarith
    -- Helper: convexity of `activeFace2D D p` gives constant strict sign of `inner · u₂` if nonzero
    have hsign_u2 : ∀ p ∈ frontier D, (∀ q ∈ activeFace2D D p, inner ℝ q u₂ ≠ 0) →
        Illum2D D u₂ p ∨ Illum2D D (-u₂) p := by
      intro p hp_fr hne0
      by_cases hall : ∀ q ∈ activeFace2D D p, inner ℝ q u₂ < 0
      · left; exact ⟨hu₂_ne, hall⟩
      · right
        push Not at hall
        obtain ⟨q₀, hq₀, hq₀ge⟩ := hall
        have hq₀pos : 0 < inner ℝ q₀ u₂ := lt_of_le_of_ne hq₀ge (Ne.symm (hne0 q₀ hq₀))
        refine ⟨neg_ne_zero.mpr hu₂_ne, fun q hq => ?_⟩
        rw [inner_neg_right, neg_lt_zero]
        by_contra hle; push Not at hle
        have hqneg : inner ℝ q u₂ < 0 := lt_of_le_of_ne hle (hne0 q hq)
        let t : ℝ := inner ℝ q₀ u₂ / (inner ℝ q₀ u₂ - inner ℝ q u₂)
        have hden : 0 < inner ℝ q₀ u₂ - inner ℝ q u₂ := by linarith
        have ht0 : 0 ≤ t := div_nonneg hq₀pos.le hden.le
        have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
        let qm : Perp w.1 := (1 - t) • q₀ + t • q
        have hqm : qm ∈ activeFace2D D p := by
          refine ⟨fun z hz => ?_, ?_⟩
          · dsimp only [qm]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
            nlinarith [hq₀.1 z hz, hq.1 z hz]
          · dsimp only [qm]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hq₀.2, hq.2]; ring
        have hqm0 : inner ℝ qm u₂ = 0 := by
          dsimp only [qm, t]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
          field_simp [hden.ne']; ring
        exact hne0 qm hqm hqm0
    -- Subcase 2a vs 2b: is `E_opp` a singleton (`a = b`) or a segment (`inner u₂ a < inner u₂ b`)?
    by_cases hab_eq : a = b
    · -- Subcase 2a: `E_opp = {a}` is a singleton! Use `![-p₁, -a, u₂, -u₂]`.
      have hE_sing : ∀ z ∈ E_opp, z = a := fun z hz => by
        have h1 : inner ℝ v_mid z = inner ℝ v_mid a := by
          have := hz.2; have := haE.2; rw [inner_neg_left] at *; linarith
        have h2 : inner ℝ u₂ z = inner ℝ u₂ a :=
          le_antisymm (hab_eq ▸ hb_max hz) (ha_min hz)
        rw [horth_basis v_mid z hvmid_ne, horth_basis v_mid a hvmid_ne]
        change (inner ℝ v_mid z / ‖v_mid‖ ^ 2) • v_mid + (inner ℝ u₂ z / ‖v_mid‖ ^ 2) • u₂ =
          (inner ℝ v_mid a / ‖v_mid‖ ^ 2) • v_mid + (inner ℝ u₂ a / ‖v_mid‖ ^ 2) • u₂
        rw [h1, h2]
      refine ⟨![-p₁, -a, u₂, -u₂], ?_, ?_⟩
      · intro i; fin_cases i
        · exact neg_ne_zero.mpr hp₁_ne
        · exact neg_ne_zero.mpr ha_ne0
        · exact hu₂_ne
        · exact neg_ne_zero.mpr hu₂_ne
      · intro p hp_fr
        by_cases hp1 : p = p₁
        · refine ⟨0, neg_ne_zero.mpr hp₁_ne, fun q hq => ?_⟩
          subst hp1; simp [inner_neg_right, hq.2]
        · by_cases hpa : p = a
          · refine ⟨1, neg_ne_zero.mpr ha_ne0, fun q hq => ?_⟩
            subst hpa; simp [inner_neg_right, hq.2]
          · have hne0 : ∀ q ∈ activeFace2D D p, inner ℝ q u₂ ≠ 0 := fun q hq h0 => by
              rcases hzero_class p hp_fr q hq h0 with rfl | ⟨hpE, _⟩
              · exact hp1 rfl
              · exact hpa (hE_sing p hpE)
            rcases hsign_u2 p hp_fr hne0 with h | h
            · exact ⟨2, h⟩
            · exact ⟨3, h⟩
    · -- Subcase 2b: `a ≠ b`, delegate to `four_dir_illuminate_2d_segment`!
      exact four_dir_illuminate_2d_segment hD_comp hD_conv h0D hp₁_ne hvmid_ne hu₂_ne hm_pos hvmid_sq
        hvmid_face.2 (hrot_orth v_mid) (fun z => horth_basis v_mid z hvmid_ne)
        (fun z hz => hp_opp_max hz) haE.1 haE.2 hbE.1 hbE.2
        (fun z hzD hzm => ha_min ⟨hzD, hzm⟩) (fun z hzD hzm => hb_max ⟨hzD, hzm⟩) hab_eq
        (fun p hp_fr q hq h0 => by
          rcases hzero_class p hp_fr q hq h0 with rfl | ⟨hpE, hqeq⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hpE.1, hpE.2, hqeq⟩)
        hsign_u2
  · -- Smooth case: every `p ∈ frontier D` has a unique supporting functional!
    push Not at hcorner
    refine ⟨![e1, -e1, e2, -e2], ?_, ?_⟩
    · intro i; fin_cases i
      · exact he1_ne
      · exact neg_ne_zero.mpr he1_ne
      · exact he2_ne
      · exact neg_ne_zero.mpr he2_ne
    · intro p hp_fr
      obtain ⟨q₀, hq₀⟩ := activeFace2D_nonempty hD_comp hD_conv h0D hp_fr
      have huniq : ∀ q ∈ activeFace2D D p, q = q₀ := fun q hq => hcorner p hp_fr q hq q₀ hq₀
      have hq₀_ne : q₀ ≠ 0 := fun h => by have := hq₀.2; rw [h, inner_zero_left] at this; norm_num at this
      by_cases h1 : inner ℝ q₀ e1 < 0
      · exact ⟨0, he1_ne, fun q hq => by rw [huniq q hq]; exact h1⟩
      · by_cases h2 : 0 < inner ℝ q₀ e1
        · exact ⟨1, neg_ne_zero.mpr he1_ne, fun q hq => by
            change inner ℝ q (-e1) < 0; rw [huniq q hq, inner_neg_right]; linarith⟩
        · have he10 : inner ℝ e1 q₀ = 0 := by rw [real_inner_comm]; linarith
          have he2_ne0 : inner ℝ q₀ e2 ≠ 0 := fun h0 => hq₀_ne (by
            rw [hexpand q₀, he10, real_inner_comm q₀ e2, h0]; simp)
          rcases lt_or_gt_of_ne he2_ne0 with h3 | h4
          · exact ⟨2, he2_ne, fun q hq => by rw [huniq q hq]; exact h3⟩
          · exact ⟨3, neg_ne_zero.mpr he2_ne, fun q hq => by
              change inner ℝ q (-e2) < 0; rw [huniq q hq, inner_neg_right]; linarith⟩

/-! ### Part B: Theorem 2 — Asymmetric Planar-Shadow 6-Illumination & 6-Covering -/

/-- **Theorem 2 (Shadow Boundary 4-Illumination)**: If `0 ∈ int(K)`, `w ∈ S(K)` is segment-free,
and `Σ(K, w)` lies in an affine plane `{x | ⟨n, x⟩ = c}` (`n ≠ 0`) — including the one-sided case
where `c ≠ 0` — then `Σ(K, w)` is illuminated by 4 nonzero directions in `K`. -/
theorem planar_shadow_four_dirs {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    {w : S2} (hw : w ∈ segmentFreeSet K)
    {n : R3} (hn : n ≠ 0) {c : ℝ}
    (hplanar : ∀ x ∈ shadowBoundary K w.1, inner ℝ n x = c) :
    ∃ u : Fin 4 → R3, (∀ i, u i ≠ 0) ∧
      ∀ x ∈ shadowBoundary K w.1, ∃ i : Fin 4, Illuminates K (u i) x := by
  let D : Set (Perp w.1) := piW w.1 '' K
  have hD_comp : IsCompact D := hK.isCompact.image (piW w.1).continuous
  have hD_conv : Convex ℝ D := hK.convex.linear_image (piW w.1).toLinearMap
  have h0D : (0 : Perp w.1) ∈ interior D := by
    rw [← piW_image_interior hK w]; exact ⟨0, h0, map_zero _⟩
  have hw_norm : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
  have hpiW_adj : ∀ (a : R3) (b : Perp w.1), inner ℝ (piW w.1 a) b = inner ℝ a (b : R3) := by
    intro a b
    have hsame : piW w.1 a = piW w.1 (piW w.1 a : R3) := (SegmentFreeAux.piW_of_mem_perp _).symm
    obtain ⟨s, hs⟩ := (SegmentFreeAux.piW_eq_iff_sub_smul w a (piW w.1 a : R3)).mp hsame
    have ha : a = (piW w.1 a : R3) + s • w.1 := eq_add_of_sub_eq' hs
    conv_rhs => rw [ha]
    rw [inner_add_left, real_inner_smul_left]
    have hbw : inner ℝ w.1 (b : R3) = 0 := b.2 w.1 (Submodule.subset_span (mem_singleton w.1))
    rw [hbw, mul_zero, add_zero]; rfl
  -- Step 1: `inner n w.1 ≠ 0`
  have hnw_ne : inner ℝ n w.1 ≠ 0 := by
    intro h0nw
    have hn_perp : n ∈ Perp w.1 := fun a ha => by
      rw [Submodule.mem_span_singleton] at ha; rcases ha with ⟨t, rfl⟩
      rw [real_inner_smul_left, real_inner_comm, h0nw, mul_zero]
    let n' : Perp w.1 := ⟨n, hn_perp⟩
    have hn'_ne : n' ≠ 0 := fun h => hn (congrArg Subtype.val h)
    have hgp : 0 < gauge D n' := SegmentFreeAux.gauge_pos_of_ne_zero hD_comp h0D hn'_ne
    have hgn : 0 < gauge D (-n') := SegmentFreeAux.gauge_pos_of_ne_zero hD_comp h0D (neg_ne_zero.mpr hn'_ne)
    let p₁ : Perp w.1 := (gauge D n')⁻¹ • n'
    let p₂ : Perp w.1 := (gauge D (-n'))⁻¹ • (-n')
    have hp₁_fr : p₁ ∈ frontier D := SegmentFreeAux.gauge_inv_smul_mem_frontier hD_comp hD_conv h0D hn'_ne
    have hp₂_fr : p₂ ∈ frontier D :=
      SegmentFreeAux.gauge_inv_smul_mem_frontier hD_comp hD_conv h0D (neg_ne_zero.mpr hn'_ne)
    obtain ⟨x₁, hx₁K, hpx₁⟩ := (shadowBoundary_fiber_unique hK hw hp₁_fr).exists
    obtain ⟨x₂, hx₂K, hpx₂⟩ := (shadowBoundary_fiber_unique hK hw hp₂_fr).exists
    have hx₁_sb : x₁ ∈ shadowBoundary K w.1 :=
      mem_shadowBoundary_of_mem_K_of_piW_mem_frontier hK w hx₁K (hpx₁.symm ▸ hp₁_fr)
    have hx₂_sb : x₂ ∈ shadowBoundary K w.1 :=
      mem_shadowBoundary_of_mem_K_of_piW_mem_frontier hK w hx₂K (hpx₂.symm ▸ hp₂_fr)
    have h1 : inner ℝ n x₁ = (gauge D n')⁻¹ * ‖n'‖ ^ 2 := by
      have : inner ℝ n x₁ = inner ℝ n' (piW w.1 x₁) := by
        rw [real_inner_comm, ← hpiW_adj x₁ n', real_inner_comm]
      rw [this, hpx₁]; dsimp only [p₁]
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    have h2 : inner ℝ n x₂ = -((gauge D (-n'))⁻¹ * ‖n'‖ ^ 2) := by
      have : inner ℝ n x₂ = inner ℝ n' (piW w.1 x₂) := by
        rw [real_inner_comm, ← hpiW_adj x₂ n', real_inner_comm]
      rw [this, hpx₂]; dsimp only [p₂]
      rw [real_inner_smul_right, inner_neg_right, real_inner_self_eq_norm_sq]; ring
    have hpos1 : 0 < (gauge D n')⁻¹ * ‖n'‖ ^ 2 := by positivity
    have hpos2 : 0 < (gauge D (-n'))⁻¹ * ‖n'‖ ^ 2 := by positivity
    have heq1 := hplanar x₁ hx₁_sb
    have heq2 := hplanar x₂ hx₂_sb
    linarith
  -- Step 2: Affine lifting `L p + c₀ • w.1` mapping `D` into `K` and `frontier D` onto `Σ(K, w)`
  let L : Perp w.1 →ₗ[ℝ] R3 :=
    { toFun := fun p => (p : R3) - (inner ℝ n (p : R3) / inner ℝ n w.1) • w.1
      map_add' := fun p q => by
        simp only [Submodule.coe_add, inner_add_right, add_div, add_smul]; abel
      map_smul' := fun r p => by
        simp only [SetLike.val_smul, real_inner_smul_right, mul_div_assoc, smul_sub, smul_smul,
          RingHom.id_apply] }
  let c₀ : ℝ := c / inner ℝ n w.1
  have hL_on_sb : ∀ x ∈ shadowBoundary K w.1, L (piW w.1 x) + c₀ • w.1 = x := by
    intro x hx_sb
    have hsame : piW w.1 x = piW w.1 (piW w.1 x : R3) := (SegmentFreeAux.piW_of_mem_perp _).symm
    obtain ⟨s, hs⟩ := (SegmentFreeAux.piW_eq_iff_sub_smul w x (piW w.1 x : R3)).mp hsame
    have hx_form : x = (piW w.1 x : R3) + s • w.1 := eq_add_of_sub_eq' hs
    have hcn : inner ℝ n x = c := hplanar x hx_sb
    rw [hx_form, inner_add_right, real_inner_smul_right] at hcn
    have hs_eq : s = c₀ - inner ℝ n (piW w.1 x : R3) / inner ℝ n w.1 := by
      dsimp only [c₀]; field_simp [hnw_ne]; linarith
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk]
    conv_rhs => rw [hx_form, hs_eq]
    rw [sub_smul]; abel
  have hL_maps_fr : ∀ p ∈ frontier D, L p + c₀ • w.1 ∈ K := by
    intro p hp_fr
    obtain ⟨x, hxK, hpx⟩ := (shadowBoundary_fiber_unique hK hw hp_fr).exists
    have hx_sb : x ∈ shadowBoundary K w.1 :=
      mem_shadowBoundary_of_mem_K_of_piW_mem_frontier hK w hxK (hpx.symm ▸ hp_fr)
    rw [← hpx, hL_on_sb x hx_sb]; exact hxK
  have hL_maps_0 : c₀ • w.1 ∈ K := by
    obtain ⟨e1, _, horth⟩ := exists_orthonormalPair_perp w
    have he1_ne : e1 ≠ 0 := fun h => by have := horth.1; rw [h, norm_zero] at this; norm_num at this
    have hg1 : 0 < gauge D e1 := SegmentFreeAux.gauge_pos_of_ne_zero hD_comp h0D he1_ne
    have hg2 : 0 < gauge D (-e1) := SegmentFreeAux.gauge_pos_of_ne_zero hD_comp h0D (neg_ne_zero.mpr he1_ne)
    let p₁ : Perp w.1 := (gauge D e1)⁻¹ • e1
    let p₂ : Perp w.1 := (gauge D (-e1))⁻¹ • (-e1)
    have hx1 : L p₁ + c₀ • w.1 ∈ K :=
      hL_maps_fr p₁ (SegmentFreeAux.gauge_inv_smul_mem_frontier hD_comp hD_conv h0D he1_ne)
    have hx2 : L p₂ + c₀ • w.1 ∈ K :=
      hL_maps_fr p₂ (SegmentFreeAux.gauge_inv_smul_mem_frontier hD_comp hD_conv h0D (neg_ne_zero.mpr he1_ne))
    let a : ℝ := gauge D e1 / (gauge D e1 + gauge D (-e1))
    let b : ℝ := gauge D (-e1) / (gauge D e1 + gauge D (-e1))
    have hden : 0 < gauge D e1 + gauge D (-e1) := by linarith
    have hab : a + b = 1 := by dsimp only [a, b]; field_simp [hden.ne']
    have h0_eq : a • p₁ + b • p₂ = 0 := by
      dsimp only [a, b, p₁, p₂]
      rw [smul_smul, smul_neg, smul_neg, smul_smul]
      have h1 : gauge D e1 / (gauge D e1 + gauge D (-e1)) * (gauge D e1)⁻¹ = (gauge D e1 + gauge D (-e1))⁻¹ := by
        field_simp [hden.ne', hg1.ne']
      have h2 : gauge D (-e1) / (gauge D e1 + gauge D (-e1)) * (gauge D (-e1))⁻¹ = (gauge D e1 + gauge D (-e1))⁻¹ := by
        field_simp [hden.ne', hg2.ne']
      rw [h1, h2, add_neg_cancel]
    have hcomb : a • (L p₁ + c₀ • w.1) + b • (L p₂ + c₀ • w.1) = c₀ • w.1 := by
      rw [smul_add, smul_add]
      have : a • L p₁ + b • L p₂ = 0 := by rw [← map_smul, ← map_smul, ← map_add, h0_eq, map_zero]
      calc a • L p₁ + a • (c₀ • w.1) + (b • L p₂ + b • (c₀ • w.1))
          = (a • L p₁ + b • L p₂) + (a + b) • (c₀ • w.1) := by rw [add_smul]; abel
        _ = c₀ • w.1 := by rw [this, hab, one_smul, zero_add]
    rw [← hcomb]
    exact hK.convex hx1 hx2 (div_nonneg hg1.le hden.le) (div_nonneg hg2.le hden.le) hab
  have hL_maps_D : ∀ p ∈ D, L p + c₀ • w.1 ∈ K := by
    intro p hpD
    by_cases hp0 : p = 0
    · rw [hp0, map_zero, zero_add]; exact hL_maps_0
    · have hg_pos : 0 < gauge D p := SegmentFreeAux.gauge_pos_of_ne_zero hD_comp h0D hp0
      have hg_le1 : gauge D p ≤ 1 := gauge_le_one_of_mem hpD
      let q : Perp w.1 := (gauge D p)⁻¹ • p
      have hq_fr : q ∈ frontier D := SegmentFreeAux.gauge_inv_smul_mem_frontier hD_comp hD_conv h0D hp0
      have hLqK : L q + c₀ • w.1 ∈ K := hL_maps_fr q hq_fr
      have hp_eq : p = gauge D p • q := by
        dsimp only [q]; rw [smul_smul, mul_inv_cancel₀ hg_pos.ne', one_smul]
      have hcomb : L p + c₀ • w.1 = (1 - gauge D p) • (c₀ • w.1) + gauge D p • (L q + c₀ • w.1) := by
        conv_lhs => rw [hp_eq]
        rw [map_smul, smul_add, sub_smul, one_smul]; abel
      rw [hcomb]
      exact hK.convex hL_maps_0 hLqK (sub_nonneg.mpr hg_le1) hg_pos.le (sub_add_cancel 1 _)
  -- Step 3: Adjoint pullback `pull y` with `inner (pull y) v = inner y (L v)`
  let pull : R3 → Perp w.1 := fun y =>
    piW w.1 y - (inner ℝ y w.1 / inner ℝ n w.1) • piW w.1 n
  have hpull_eq : ∀ (y : R3) (v : Perp w.1), inner ℝ (pull y) v = inner ℝ y (L v) := by
    intro y v
    simp only [pull, L, LinearMap.coe_mk, AddHom.coe_mk]
    rw [inner_sub_left, real_inner_smul_left, hpiW_adj y v, hpiW_adj n v,
      inner_sub_right, real_inner_smul_right]; ring
  -- Step 4: Apply asymmetric 2D 4-direction illumination to `D`, build a compact shrinking, and tilt!
  obtain ⟨e1, e2, horth⟩ := exists_orthonormalPair_perp w
  obtain ⟨v, hv_ne, hv_illum⟩ := four_dir_illuminate_2d hD_comp hD_conv h0D horth
  -- Open cover shrinking of compact `frontier D` by `{U i = {p ∈ frontier D | Illum2D D (v i) p}}`
  have hopen_ball : ∀ p ∈ frontier D, ∃ (i : Fin 4) (r : ℝ), 0 < r ∧
      Metric.closedBall p r ∩ frontier D ⊆ {q ∈ frontier D | Illum2D D (v i) q} := by
    intro p hp_fr
    obtain ⟨i, hi⟩ := hv_illum p hp_fr
    have hcompl_open : IsOpen ({q ∈ frontier D | ¬ Illum2D D (v i) q}ᶜ) :=
      (isClosed_not_illum2D hD_comp h0D (v i)).isOpen_compl
    have hp_mem : p ∈ {q ∈ frontier D | ¬ Illum2D D (v i) q}ᶜ := by simp [hi]
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hcompl_open p hp_mem
    refine ⟨i, r / 2, by positivity, fun q ⟨hqb, hqfr⟩ => ?_⟩
    have hq_in : q ∈ Metric.ball p r := by
      rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hqb; linarith
    have hnot := hball hq_in
    simp only [mem_compl_iff, mem_ofPred_eq, not_and, not_not] at hnot
    exact ⟨hqfr, hnot hqfr⟩
  -- Finite open subcover of `frontier D`
  have hfr_comp : IsCompact (frontier D) :=
    hD_comp.of_isClosed_subset isClosed_frontier (fun p hp => (hD_comp.isClosed.frontier_eq ▸ hp).1)
  have hball_cover : frontier D ⊆ ⋃ (p : frontier D),
      Metric.ball p.1 (Classical.choose (Classical.choose_spec (hopen_ball p.1 p.2))) := by
    intro p hp
    rw [mem_iUnion]
    refine ⟨⟨p, hp⟩, Metric.mem_ball_self (Classical.choose_spec (Classical.choose_spec (hopen_ball p hp))).1⟩
  obtain ⟨S_fin, hS_cov⟩ := hfr_comp.elim_finite_subcover
    (fun p : frontier D => Metric.ball p.1 (Classical.choose (Classical.choose_spec (hopen_ball p.1 p.2))))
    (fun _ => isOpen_ball) hball_cover
  let idxOf : frontier D → Fin 4 := fun p => Classical.choose (hopen_ball p.1 p.2)
  let radOf : frontier D → ℝ := fun p => Classical.choose (Classical.choose_spec (hopen_ball p.1 p.2))
  let A : Fin 4 → Set (Perp w.1) := fun i =>
    ⋃ p ∈ S_fin.filter (fun p => idxOf p = i), Metric.closedBall p.1 (radOf p) ∩ frontier D
  have hA_comp : ∀ i : Fin 4, IsCompact (A i) := fun i =>
    (S_fin.filter (fun p => idxOf p = i)).isCompact_biUnion fun p _ =>
      hfr_comp.of_isClosed_subset (isClosed_closedBall.inter isClosed_frontier) inter_subset_right
  have hA_illum : ∀ (i : Fin 4) (p : Perp w.1), p ∈ A i → p ∈ frontier D ∧ Illum2D D (v i) p := by
    intro i p hp
    simp only [A, mem_iUnion] at hp
    obtain ⟨q, hq_mem, hpq⟩ := hp
    have hqi : idxOf q = i := (Finset.mem_filter.mp hq_mem).2
    have hsub := (Classical.choose_spec (Classical.choose_spec (hopen_ball q.1 q.2))).2
    rw [← hqi]
    exact hsub hpq
  have hA_cover : ∀ p ∈ frontier D, ∃ i : Fin 4, p ∈ A i := by
    intro p hp
    have hmem := hS_cov hp
    simp only [mem_iUnion] at hmem
    obtain ⟨q, hqS, hpq⟩ := hmem
    refine ⟨idxOf q, ?_⟩
    simp only [A, mem_iUnion]
    exact ⟨q, Finset.mem_filter.mpr ⟨hqS, rfl⟩, Metric.ball_subset_closedBall hpq, hp⟩
  -- Lift each compact `A i ⊆ frontier D` to compact `B i ⊆ shadowBoundary K w.1`, and tilt along `w_in = -c₀ • w.1`!
  let lift : Perp w.1 → R3 := fun p => L p + c₀ • w.1
  have hlift_cont : Continuous lift :=
    (L.continuous_of_finiteDimensional).add continuous_const
  let w_in : R3 := -c₀ • w.1
  have hex_dir : ∀ i : Fin 4, ∃ ε : ℝ, 0 < ε ∧
      ∀ p ∈ A i, ∀ y ∈ activeFace K (lift p), inner ℝ y (L (v i) + ε • w_in) < 0 := by
    intro i
    let F : Set R3 := activeFaceUnion K (lift '' A i)
    have hF_comp : IsCompact F := activeFaceUnion_isCompact h0 ((hA_comp i).image hlift_cont)
    obtain ⟨ε, hε, htilt⟩ := compact_tilt_neg hF_comp (u := L (v i)) (d := w_in)
      (fun y hy => by
        simp only [F, activeFaceUnion, mem_iUnion] at hy
        obtain ⟨_, ⟨p, hpA, rfl⟩, hy_act⟩ := hy
        have hα_le : inner ℝ y (c₀ • w.1) ≤ 1 := hy_act.1 _ hL_maps_0
        have hpull_D : ∀ z ∈ D, inner ℝ (pull y) z ≤ 1 - inner ℝ y (c₀ • w.1) := fun z hz => by
          have h1 := hy_act.1 (L z + c₀ • w.1) (hL_maps_D z hz)
          rw [inner_add_right, ← hpull_eq y z] at h1; linarith
        have hpull_p : inner ℝ (pull y) p = 1 - inner ℝ y (c₀ • w.1) := by
          have h1 := hy_act.2; dsimp only [lift] at h1
          rw [inner_add_right, ← hpull_eq y p] at h1; linarith
        rw [← hpull_eq y (v i)]
        rcases eq_or_lt_of_le hα_le with hα1 | hαlt
        · -- `inner y (c₀ • w) = 1` forces `pull y = 0`!
          have hpull0 : pull y = 0 := by
            by_contra hne
            obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0D)
            have hpn : 0 < ‖pull y‖ := norm_pos_iff.mpr hne
            have hmem : (r / (2 * ‖pull y‖)) • pull y ∈ D := by
              apply hball
              rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
              have : r / (2 * ‖pull y‖) * ‖pull y‖ = r / 2 := by field_simp [hpn.ne']
              linarith
            have hle := hpull_D _ hmem
            rw [hα1, sub_self, real_inner_smul_right, real_inner_self_eq_norm_sq] at hle
            have : 0 < r / (2 * ‖pull y‖) * ‖pull y‖ ^ 2 := by positivity
            linarith
          rw [hpull0, inner_zero_left]
        · have hpos : 0 < 1 - inner ℝ y (c₀ • w.1) := sub_pos.mpr hαlt
          let q : Perp w.1 := (1 - inner ℝ y (c₀ • w.1))⁻¹ • pull y
          have hq_act : q ∈ activeFace2D D p := by
            refine ⟨fun z hz => ?_, ?_⟩
            · dsimp only [q]; rw [real_inner_smul_left]
              calc (1 - inner ℝ y (c₀ • w.1))⁻¹ * inner ℝ (pull y) z
                  ≤ (1 - inner ℝ y (c₀ • w.1))⁻¹ * (1 - inner ℝ y (c₀ • w.1)) :=
                    mul_le_mul_of_nonneg_left (hpull_D z hz) (inv_nonneg.mpr hpos.le)
                _ = 1 := inv_mul_cancel₀ hpos.ne'
            · dsimp only [q]; rw [real_inner_smul_left, hpull_p, inv_mul_cancel₀ hpos.ne']
          have hlt := (hA_illum i p hpA).2.2 q hq_act
          dsimp only [q] at hlt; rw [real_inner_smul_left] at hlt
          have hneg : inner ℝ (pull y) (v i) < 0 := by nlinarith [inv_pos.mpr hpos]
          exact hneg.le)
      (fun y hy h0lv => by
        simp only [F, activeFaceUnion, mem_iUnion] at hy
        obtain ⟨_, ⟨p, hpA, rfl⟩, hy_act⟩ := hy
        have hα_le : inner ℝ y (c₀ • w.1) ≤ 1 := hy_act.1 _ hL_maps_0
        have hpull_D : ∀ z ∈ D, inner ℝ (pull y) z ≤ 1 - inner ℝ y (c₀ • w.1) := fun z hz => by
          have h1 := hy_act.1 (L z + c₀ • w.1) (hL_maps_D z hz)
          rw [inner_add_right, ← hpull_eq y z] at h1; linarith
        have hpull_p : inner ℝ (pull y) p = 1 - inner ℝ y (c₀ • w.1) := by
          have h1 := hy_act.2; dsimp only [lift] at h1
          rw [inner_add_right, ← hpull_eq y p] at h1; linarith
        rcases eq_or_lt_of_le hα_le with hα1 | hαlt
        · dsimp only [w_in]
          rw [neg_smul, inner_neg_right, hα1]; norm_num
        · exfalso
          have hpos : 0 < 1 - inner ℝ y (c₀ • w.1) := sub_pos.mpr hαlt
          let q : Perp w.1 := (1 - inner ℝ y (c₀ • w.1))⁻¹ • pull y
          have hq_act : q ∈ activeFace2D D p := by
            refine ⟨fun z hz => ?_, ?_⟩
            · dsimp only [q]; rw [real_inner_smul_left]
              calc (1 - inner ℝ y (c₀ • w.1))⁻¹ * inner ℝ (pull y) z
                  ≤ (1 - inner ℝ y (c₀ • w.1))⁻¹ * (1 - inner ℝ y (c₀ • w.1)) :=
                    mul_le_mul_of_nonneg_left (hpull_D z hz) (inv_nonneg.mpr hpos.le)
                _ = 1 := inv_mul_cancel₀ hpos.ne'
            · dsimp only [q]; rw [real_inner_smul_left, hpull_p, inv_mul_cancel₀ hpos.ne']
          have hlt := (hA_illum i p hpA).2.2 q hq_act
          dsimp only [q] at hlt; rw [real_inner_smul_left, hpull_eq y (v i), h0lv, mul_zero] at hlt
          exact lt_irrefl 0 hlt)
    exact ⟨ε, hε, fun p hpA y hy => htilt y (mem_biUnion (mem_image_of_mem lift hpA) hy)⟩
  choose ε hε hε_illum using hex_dir
  let u : Fin 4 → R3 := fun i => L (v i) + ε i • w_in
  have hu_ne : ∀ i : Fin 4, u i ≠ 0 := fun i h0u => by
    apply hv_ne i
    have h1 := congrArg (piW w.1) h0u
    simp only [u, L, w_in, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_sub, map_smul, map_zero,
      SegmentFreeAux.piW_of_mem_perp, SegmentFreeAux.piW_self, smul_zero, sub_zero, add_zero] at h1
    exact h1
  refine ⟨u, hu_ne, fun x hx_sb => ?_⟩
  obtain ⟨i, hiA⟩ := hA_cover (piW w.1 x) hx_sb.2
  refine ⟨i, ?_⟩
  rw [illuminates_iff_activeFace hK h0 hx_sb.1 (hu_ne i)]
  intro y hy
  have hx_eq : lift (piW w.1 x) = x := hL_on_sb x hx_sb
  exact hε_illum i (piW w.1 x) hiA y (hx_eq.symm ▸ hy)

/-- **Theorem 2 (Full 6-Illumination Form)**: Every compact convex body `K ⊂ ℝ³` with nonempty
interior admitting a segment-free unit direction `w` with planar shadow boundary is illuminated
by 6 nonzero directions. -/
theorem planar_shadow_six_dirs_illumination
    {K : Set R3} (hK : IsConvexBody K) {w : S2} (hw : w ∈ segmentFreeSet K)
    {n : R3} (hn : n ≠ 0) {c : ℝ}
    (hplanar : ∀ x ∈ frontier K, ¬ Illuminates K w.1 x → ¬ Illuminates K (-w.1) x → inner ℝ n x = c) :
    ∃ d : Fin 6 → R3, (∀ i, d i ≠ 0) ∧ IlluminatesBoundary K d := by
  have hw_ne : w.1 ≠ 0 := fun h => by
    have := mem_sphere_zero_iff_norm.mp w.2; rw [h, norm_zero] at this; norm_num at this
  -- Translate so `0 ∈ interior K₀`
  obtain ⟨p₀, hp₀⟩ := hK.interior_nonempty
  let T : R3 ≃ₜ R3 := Homeomorph.addLeft (-p₀)
  let K₀ : Set R3 := T '' K
  have hK₀ : IsConvexBody K₀ :=
    ⟨hK.isCompact.image T.continuous, hK.convex.translate (-p₀),
     ⟨0, by rw [← T.image_interior K]; exact ⟨p₀, hp₀, by change -p₀ + p₀ = 0; abel⟩⟩⟩
  have h0K₀ : (0 : R3) ∈ interior K₀ := by
    rw [← T.image_interior K]; exact ⟨p₀, hp₀, by change -p₀ + p₀ = 0; abel⟩
  have hw₀ : w ∈ segmentFreeSet K₀ := by
    intro a ha b hb hab hseg hpar
    have ha' : a + p₀ ∈ frontier K := by
      rw [← T.image_frontier K] at ha; obtain ⟨x, hx, hxe⟩ := ha
      have h1 : x = a + p₀ := by change -p₀ + x = a at hxe; rw [← hxe]; abel
      exact h1 ▸ hx
    have hb' : b + p₀ ∈ frontier K := by
      rw [← T.image_frontier K] at hb; obtain ⟨x, hx, hxe⟩ := hb
      have h1 : x = b + p₀ := by change -p₀ + x = b at hxe; rw [← hxe]; abel
      exact h1 ▸ hx
    have hseg' : segment ℝ (a + p₀) (b + p₀) ⊆ frontier K := by
      rintro y ⟨r, s, hr, hs, hrs, rfl⟩
      have h1 : T (r • (a + p₀) + s • (b + p₀)) = r • a + s • b := by
        change -p₀ + (r • (a + p₀) + s • (b + p₀)) = r • a + s • b
        rw [smul_add, smul_add]
        calc -p₀ + (r • a + r • p₀ + (s • b + s • p₀))
            = r • a + s • b + (r + s) • p₀ + -p₀ := by rw [add_smul]; abel
          _ = r • a + s • b := by rw [hrs, one_smul]; abel
      have hy0 : r • a + s • b ∈ frontier K₀ := hseg ⟨r, s, hr, hs, hrs, rfl⟩
      rw [← T.image_frontier K] at hy0
      obtain ⟨z, hz, hz_eq⟩ := hy0
      have : z = r • (a + p₀) + s • (b + p₀) := T.injective (hz_eq.trans h1.symm)
      exact this ▸ hz
    exact hw (a + p₀) ha' (b + p₀) hb' (fun h => hab (by simpa using h)) hseg'
      (by rcases hpar with ⟨t, ht⟩; exact ⟨t, by abel_nf at ht ⊢; exact ht⟩)
  have hplanar₀ : ∀ x ∈ shadowBoundary K₀ w.1, inner ℝ n x = c - inner ℝ n p₀ := by
    intro x hx_sb
    have hx_fr₀ : x ∈ frontier K₀ := hx_sb.1
    have hx_fr : x + p₀ ∈ frontier K := by
      rw [← T.image_frontier K] at hx_fr₀; obtain ⟨z, hz, hze⟩ := hx_fr₀
      have h1 : z = x + p₀ := by change -p₀ + z = x at hze; rw [← hze]; abel
      exact h1 ▸ hz
    have hnot_w : ¬ Illuminates K w.1 (x + p₀) := by
      rintro ⟨_, t, ht, hxt⟩
      have hxt0 : x + t • w.1 ∈ interior K₀ := by
        rw [← T.image_interior K]; refine ⟨x + p₀ + t • w.1, hxt, ?_⟩
        change -p₀ + (x + p₀ + t • w.1) = x + t • w.1; abel
      have hproj : piW w.1 x ∈ interior (piW w.1 '' K₀) := by
        rw [← piW_image_interior hK₀ w]
        exact ⟨x + t • w.1, hxt0, by rw [map_add, map_smul, SegmentFreeAux.piW_self, smul_zero, add_zero]⟩
      exact hx_sb.2.2 hproj
    have hnot_nw : ¬ Illuminates K (-w.1) (x + p₀) := by
      rintro ⟨_, t, ht, hxt⟩
      have hxt0 : x + t • (-w.1) ∈ interior K₀ := by
        rw [← T.image_interior K]; refine ⟨x + p₀ + t • (-w.1), hxt, ?_⟩
        change -p₀ + (x + p₀ + t • (-w.1)) = x + t • (-w.1); abel
      have hproj : piW w.1 x ∈ interior (piW w.1 '' K₀) := by
        rw [← piW_image_interior hK₀ w]
        exact ⟨x + t • (-w.1), hxt0, by
          rw [map_add, map_smul, map_neg, SegmentFreeAux.piW_self, neg_zero, smul_zero, add_zero]⟩
      exact hx_sb.2.2 hproj
    have h1 := hplanar (x + p₀) hx_fr hnot_w hnot_nw
    rw [inner_add_right] at h1; linarith
  obtain ⟨u4, hu4_ne, hu4_sb⟩ := planar_shadow_four_dirs hK₀ h0K₀ hw₀ hn hplanar₀
  let d : Fin 6 → R3 := fun i =>
    if h : i.val < 4 then u4 ⟨i.val, h⟩
    else if i.val = 4 then w.1
    else -w.1
  have hd_ne : ∀ i : Fin 6, d i ≠ 0 := fun i => by
    dsimp only [d]; split_ifs with h1 h2
    · exact hu4_ne ⟨i.val, h1⟩
    · exact hw_ne
    · exact neg_ne_zero.mpr hw_ne
  refine ⟨d, hd_ne, fun x hx_fr => ?_⟩
  have hx₀_fr : T x ∈ frontier K₀ := by rw [← T.image_frontier K]; exact ⟨x, hx_fr, rfl⟩
  have hpull : ∀ u : R3, Illuminates K₀ u (T x) → Illuminates K u x := by
    rintro u ⟨hu_ne, t, ht, hxt⟩
    refine ⟨hu_ne, t, ht, ?_⟩
    rw [← T.image_interior K] at hxt
    obtain ⟨z, hz, hz_eq⟩ := hxt
    have hzx : z = x + t • u := T.injective (by
      rw [hz_eq]; change -p₀ + x + t • u = -p₀ + (x + t • u); abel)
    exact hzx ▸ hz
  by_cases hxsb : T x ∈ shadowBoundary K₀ w.1
  · obtain ⟨i, hi⟩ := hu4_sb (T x) hxsb
    refine ⟨⟨i.val, by omega⟩, hpull _ ?_⟩
    simpa [d, i.isLt] using hi
  · rcases illuminate_outside_shadowBoundary hK₀ w ⟨hx₀_fr, hxsb⟩ with hw1 | hw2
    · exact ⟨⟨4, by decide⟩, hpull _ (by simpa [d] using hw1)⟩
    · exact ⟨⟨5, by decide⟩, hpull _ (by simpa [d] using hw2)⟩

/-- **Theorem 2 (Covering Form, `c(K) ≤ 6`)**: Every compact convex body `K ⊂ ℝ³` with nonempty
interior admitting a segment-free unit direction `w` with planar shadow boundary is covered by
6 uniform smaller positive homothets. -/
theorem planar_shadow_six_homothets
    {K : Set R3} (hK : IsConvexBody K) {w : S2} (hw : w ∈ segmentFreeSet K)
    {n : R3} (hn : n ≠ 0) {c : ℝ}
    (hplanar : ∀ x ∈ frontier K, ¬ Illuminates K w.1 x → ¬ Illuminates K (-w.1) x → inner ℝ n x = c) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ v : Fin 6 → R3,
      K ⊆ ⋃ i : Fin 6, (fun x => r • x + v i) '' K := by
  obtain ⟨d, _, hill⟩ := planar_shadow_six_dirs_illumination hK hw hn hplanar
  exact covering_of_illuminatesBoundary hK (by norm_num : 0 < 6) hill

/-! ### Part C: Theorem 3 — Low Mean-Width Asymmetric 7-Covering (`∫ h_S < 5/4 => c(K) ≤ 7`) -/

private lemma gauge_le_mul_of_inv_smul_subset' {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : Set E} (h0B : (0 : E) ∈ interior B) {c : ℝ} (hc : 0 < c)
    (hsub : ∀ x ∈ B, c⁻¹ • x ∈ A) (v : E) :
    gauge A v ≤ c * gauge B v := by
  have hle : c⁻¹ * gauge A v ≤ gauge B v := by
    unfold gauge
    have hne : {r : ℝ | 0 < r ∧ v ∈ r • B}.Nonempty := by
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0B)
      let r : ℝ := (2 * ‖v‖ + 1) / δ
      have hr : 0 < r := div_pos (by positivity) hδ
      refine ⟨r, hr, r⁻¹ • v, hball ?_, by dsimp only; rw [smul_inv_smul₀ hr.ne']⟩
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      dsimp only [r]
      rw [inv_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ‖v‖ + 1)]
      nlinarith [norm_nonneg v]
    refine le_csInf hne ?_
    rintro r ⟨hr_pos, hr_mem⟩
    rcases hr_mem with ⟨x, hxB, rfl⟩
    have hxA : c⁻¹ • x ∈ A := hsub x hxB
    have hmemA : r • x ∈ (c * r) • A := by
      refine ⟨c⁻¹ • x, hxA, ?_⟩
      dsimp only
      rw [smul_smul, mul_comm c r, mul_assoc, mul_inv_cancel₀ hc.ne', mul_one]
    have hg : gauge A (r • x) ≤ c * r := gauge_le_of_mem (mul_nonneg hc.le hr_pos.le) hmemA
    calc c⁻¹ * gauge A (r • x) ≤ c⁻¹ * (c * r) := mul_le_mul_of_nonneg_left hg (inv_nonneg.mpr hc.le)
      _ = r := by field_simp [hc.ne']
  calc gauge A v = c * (c⁻¹ * gauge A v) := by field_simp [hc.ne']
    _ ≤ c * gauge B v := mul_le_mul_of_nonneg_left hle hc.le

private lemma outer_polytope_comparisons' {K : Set R3} (hK : IsConvexBody K)
    (hB : Metric.closedBall (0 : R3) 1 ⊆ halvedDiff K)
    {ε : ℝ} (hε : 0 < ε) {P : IrredundantPolytope}
    (hKsub : K ⊆ P.carrier) (hPsub : ∀ x ∈ P.carrier, (1 + ε)⁻¹ • x ∈ K) :
    (∀ v : R3, gauge (halvedDiff K) v ≤ (1 + ε) * ‖v‖) ∧
    (∀ u : R3, supportFn (halvedDiff P.carrier) u ≤ (1 + ε) * supportFn (halvedDiff K) u) := by
  have h1ε : 0 < 1 + ε := by linarith
  have hS_sub_SP : halvedDiff K ⊆ halvedDiff P.carrier := by
    rintro z ⟨x, hx, y, hy, rfl⟩; exact ⟨x, hKsub hx, y, hKsub hy, rfl⟩
  have hSP_inv_sub : ∀ z ∈ halvedDiff P.carrier, (1 + ε)⁻¹ • z ∈ halvedDiff K := by
    rintro z ⟨x, hx, y, hy, rfl⟩
    refine ⟨(1 + ε)⁻¹ • x, hPsub x hx, (1 + ε)⁻¹ • y, hPsub y hy, ?_⟩
    rw [← smul_sub, smul_comm]
  have hSP_body : IsConvexBody (halvedDiff P.carrier) := halvedDiff_isConvexBody P.carrier_isConvexBody
  have hSP_0 : (0 : R3) ∈ interior (halvedDiff P.carrier) := zero_mem_interior_halvedDiff P.carrier_isConvexBody
  have hS_body : IsConvexBody (halvedDiff K) := halvedDiff_isConvexBody hK
  constructor
  · intro v
    have h1 := gauge_le_mul_of_inv_smul_subset' hSP_0 h1ε hSP_inv_sub v
    have hball : Metric.ball (0 : R3) 1 ⊆ halvedDiff P.carrier :=
      Metric.ball_subset_closedBall.trans (hB.trans hS_sub_SP)
    have h2 : gauge (halvedDiff P.carrier) v ≤ ‖v‖ := by
      simpa using mul_gauge_le_norm (s := halvedDiff P.carrier) (r := (1 : ℝ)) (x := v) hball
    exact h1.trans (mul_le_mul_of_nonneg_left h2 h1ε.le)
  · intro u
    rw [supportFn_le_iff hSP_body.isCompact hSP_body.nonempty]
    intro z hz
    have hin := inner_le_supportFn hS_body.isCompact (hSP_inv_sub z hz) u
    rw [real_inner_smul_left] at hin
    calc inner ℝ z u = (1 + ε) * ((1 + ε)⁻¹ * inner ℝ z u) := by field_simp [h1ε.ne']
      _ ≤ (1 + ε) * supportFn (halvedDiff K) u := mul_le_mul_of_nonneg_left hin h1ε.le

private lemma radialShadowCurve_tendsto_of_outer_polytopes'
    {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    {P : ℕ → IrredundantPolytope}
    (hKsub : ∀ k, K ⊆ (P k).carrier)
    (hPsub : ∀ k, ∀ x ∈ (P k).carrier, (1 + (1 : ℝ) / ((k : ℝ) + 1))⁻¹ • x ∈ K)
    {w : S2} (hwK : w ∈ segmentFreeSet K) (hwP : ∀ k, w ∈ (P k).goodDirs)
    {e1 e2 : Perp w.1} (horth : IsOrthonormalPair e1 e2) (θ : ℝ) :
    Tendsto (fun k => radialShadowCurve (P k).carrier w.1 e1 e2 θ) atTop
      (𝓝 (radialShadowCurve K w.1 e1 e2 θ)) := by
  let ε : ℕ → ℝ := fun k => (1 : ℝ) / ((k : ℝ) + 1)
  have hε_pos : ∀ k, 0 < ε k := fun k => by dsimp only [ε]; positivity
  have h1ε_pos : ∀ k, 0 < 1 + ε k := fun k => by linarith [hε_pos k]
  have hε_lim : Tendsto ε atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h1ε_lim : Tendsto (fun k => 1 + ε k) atTop (𝓝 (1 : ℝ)) := by simpa using tendsto_const_nhds.add hε_lim
  have h1ε_inv_lim : Tendsto (fun k => (1 + ε k)⁻¹) atTop (𝓝 (1 : ℝ)) := by simpa using h1ε_lim.inv₀ one_ne_zero
  let D : Set (Perp w.1) := piW w.1 '' K
  let Dk : ℕ → Set (Perp w.1) := fun k => piW w.1 '' (P k).carrier
  have hDcomp : IsCompact D := hK.isCompact.image (piW w.1).continuous
  have h0D : (0 : Perp w.1) ∈ interior D := by rw [← piW_image_interior hK w]; exact ⟨0, h0, map_zero _⟩
  have hDabs : Absorbent ℝ D := absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp h0D)
  have h0Dk : ∀ k, (0 : Perp w.1) ∈ interior (Dk k) := fun k => by
    rw [← piW_image_interior (P k).carrier_isConvexBody w]; exact ⟨0, (P k).zero_mem_interior, map_zero _⟩
  let u : Perp w.1 := uVec e1 e2 θ
  have hu_norm : ‖u‖ = 1 := SegmentFreeAux.norm_uVec horth θ
  have hgauge_D_pos : 0 < gauge D u :=
    SegmentFreeAux.gauge_pos_of_ne_zero hDcomp h0D (fun h => by rw [h, norm_zero] at hu_norm; norm_num at hu_norm)
  have hgauge_lim : Tendsto (fun k => gauge (Dk k) u) atTop (𝓝 (gauge D u)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun k => (1 + ε k)⁻¹ * gauge D u) (h := fun _ => gauge D u)
      (by simpa using h1ε_inv_lim.mul_const (gauge D u)) tendsto_const_nhds ?_ ?_
    · intro k
      have hinv : ∀ z ∈ Dk k, (1 + ε k)⁻¹ • z ∈ D := by
        rintro _ ⟨x, hxP, rfl⟩; exact ⟨(1 + ε k)⁻¹ • x, hPsub k x hxP, map_smul (piW w.1) _ x⟩
      have hle := gauge_le_mul_of_inv_smul_subset' (h0Dk k) (h1ε_pos k) hinv u
      calc (1 + ε k)⁻¹ * gauge D u ≤ (1 + ε k)⁻¹ * ((1 + ε k) * gauge (Dk k) u) :=
            mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (h1ε_pos k).le)
        _ = gauge (Dk k) u := by field_simp [(h1ε_pos k).ne']
    · intro k; exact gauge_mono hDabs (image_mono (hKsub k)) u
  have hproj_lim : Tendsto (fun k => piW w.1 (radialShadowCurve (P k).carrier w.1 e1 e2 θ)) atTop
      (𝓝 (radialShadowProj K w.1 e1 e2 θ)) := by
    have heq : (fun k => piW w.1 (radialShadowCurve (P k).carrier w.1 e1 e2 θ)) =
        fun k => (gauge (Dk k) u)⁻¹ • u := by
      funext k
      have hwPk := (goodDirs_isOpen_and_measure_one (P k)).2.2 (hwP k)
      exact ((radialShadowCurve_spec (P k).carrier_isConvexBody (P k).zero_mem_interior hwPk horth).2.2.1 θ).2
    rw [heq]; exact (hgauge_lim.inv₀ hgauge_D_pos.ne').smul_const u
  let x : ℕ → R3 := fun k => (1 + ε k)⁻¹ • radialShadowCurve (P k).carrier w.1 e1 e2 θ
  have hxK : ∀ k, x k ∈ K := fun k => by
    have hwPk := (goodDirs_isOpen_and_measure_one (P k)).2.2 (hwP k)
    have hfr := ((radialShadowCurve_spec (P k).carrier_isConvexBody (P k).zero_mem_interior hwPk horth).2.2.1 θ).1.1
    exact hPsub k _ ((convexBody_frontier_eq (P k).carrier_isConvexBody ▸ hfr).1)
  have hspecK := radialShadowCurve_spec hK h0 hwK horth
  have hx_lim : Tendsto x atTop (𝓝 (radialShadowCurve K w.1 e1 e2 θ)) := by
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot; push Not at hnot
    obtain ⟨δ, hδ, hfreq⟩ := hnot
    let next : ℕ → ℕ := fun n => Classical.choose (hfreq n)
    have hnext_ge : ∀ n, n ≤ next n := fun n => (Classical.choose_spec (hfreq n)).1
    have hnext_dist : ∀ n, δ ≤ dist (x (next n)) (radialShadowCurve K w.1 e1 e2 θ) :=
      fun n => (Classical.choose_spec (hfreq n)).2
    let φ : ℕ → ℕ := fun j => Nat.rec (next 0) (fun _ prev => next (prev + 1)) j
    have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun j => Nat.lt_of_succ_le (hnext_ge (φ j + 1))
    have hφ_dist : ∀ j, δ ≤ dist (x (φ j)) (radialShadowCurve K w.1 e1 e2 θ) := fun j => by
      cases j with | zero => exact hnext_dist 0 | succ j => exact hnext_dist (φ j + 1)
    obtain ⟨a, haK, ψ, hψ_strict, ha_lim⟩ := hK.isCompact.tendsto_subseq (fun j => hxK (φ j))
    let σ : ℕ → ℕ := φ ∘ ψ
    have hσ_tendsto : Tendsto σ atTop atTop := (hφ_strict.comp hψ_strict).tendsto_atTop
    have hγσ_lim : Tendsto (fun j => radialShadowCurve (P (σ j)).carrier w.1 e1 e2 θ) atTop (𝓝 a) := by
      have heq : (fun j => radialShadowCurve (P (σ j)).carrier w.1 e1 e2 θ) =
          fun j => (1 + ε (σ j)) • x (σ j) := by
        funext j; dsimp only [x]; rw [smul_smul, mul_inv_cancel₀ (h1ε_pos (σ j)).ne', one_smul]
      rw [heq]; simpa [σ] using (h1ε_lim.comp hσ_tendsto).smul ha_lim
    have hpi_eq : piW w.1 a = radialShadowProj K w.1 e1 e2 θ :=
      tendsto_nhds_unique ((piW w.1).continuous.continuousAt.tendsto.comp hγσ_lim) (hproj_lim.comp hσ_tendsto)
    have hγ_memK : radialShadowCurve K w.1 e1 e2 θ ∈ K :=
      (convexBody_frontier_eq hK ▸ (hspecK.2.2.1 θ).1.1).1
    have ha_eq : a = radialShadowCurve K w.1 e1 e2 θ :=
      (shadowBoundary_fiber_unique hK hwK (hspecK.2.2.2.2 θ)).unique ⟨haK, hpi_eq⟩ ⟨hγ_memK, (hspecK.2.2.1 θ).2⟩
    rw [ha_eq] at ha_lim
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ha_lim) δ hδ
    have hlt : dist (x (φ (ψ N))) (radialShadowCurve K w.1 e1 e2 θ) < δ := hN N le_rfl
    linarith [hφ_dist (ψ N)]
  have hγ_eq : (fun k => radialShadowCurve (P k).carrier w.1 e1 e2 θ) = fun k => (1 + ε k) • x k := by
    funext k; dsimp only [x]; rw [smul_smul, mul_inv_cancel₀ (h1ε_pos k).ne', one_smul]
  rw [hγ_eq]; simpa using h1ε_lim.smul hx_lim

/-- **Parametric Short Shadow Boundary Theorem**: If `B³ ⊆ S = ½(K - K)` and `∫_{S²} h_S dσ̃ < C / 8`
(`C > 0`), there exists a segment-free direction `w* ∈ S(K)` with `0 < L_S(Σ(K, w*)) < C`. -/
theorem exists_short_shadow_boundary_of_bound
    {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    (hB : Metric.closedBall (0 : R3) 1 ⊆ halvedDiff K)
    {C : ℝ} (hC : 0 < C)
    (hmean : ∫ u : S2, supportFn (halvedDiff K) u.1 ∂σSphere < C / 8) :
    ∃ (w : S2) (e1 e2 : Perp w.1),
      w ∈ segmentFreeSet K ∧
      IsOrthonormalPair e1 e2 ∧
      0 < curveVar (halvedDiff K) (radialShadowCurve K w.1 e1 e2) 0 (2 * Real.pi) ∧
      curveVar (halvedDiff K) (radialShadowCurve K w.1 e1 e2) 0 (2 * Real.pi) < ENNReal.ofReal C := by
  have : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : R3) 1)
  let S : Set R3 := halvedDiff K
  have hS : IsConvexBody S := halvedDiff_isConvexBody hK
  have hS0 : (0 : R3) ∈ interior S := zero_mem_interior_halvedDiff hK
  have hSsym : ∀ x, x ∈ S ↔ -x ∈ S := halvedDiff_symm K
  let ε : ℕ → ℝ := fun k => (1 : ℝ) / ((k : ℝ) + 1)
  have hε_pos : ∀ k, 0 < ε k := fun k => by dsimp only [ε]; positivity
  have h1ε_pos : ∀ k, 0 < 1 + ε k := fun k => by linarith [hε_pos k]
  choose P hKsub hPsub using fun k => exists_outer_irredundant_polytope hK h0 (hε_pos k)
  let Ω : Set S2 := segmentFreeSet K ∩ ⋂ k : ℕ, (P k).goodDirs
  have hΩ_compl_zero : σSphere Ωᶜ = 0 := by
    have hcompl : Ωᶜ = (segmentFreeSet K)ᶜ ∪ ⋃ k : ℕ, ((P k).goodDirs)ᶜ := by
      simp only [Ω, compl_inter, compl_iInter]
    rw [hcompl]
    have hsf_compl : σSphere (segmentFreeSet K)ᶜ = 0 := by
      have hsum : σSphere (segmentFreeSet K) + σSphere (segmentFreeSet K)ᶜ = 1 := by
        rw [measure_add_measure_compl (segmentFreeSet_measurable_and_measure_one hK).1, measure_univ]
      rw [(segmentFreeSet_measurable_and_measure_one hK).2] at hsum
      by_contra hne
      have hgt : (1 : ℝ≥0∞) < 1 + σSphere (segmentFreeSet K)ᶜ := ENNReal.lt_add_right ENNReal.one_ne_top hne
      rw [hsum] at hgt; exact lt_irrefl 1 hgt
    refine measure_union_null hsf_compl (measure_iUnion_null fun k => ?_)
    have hsum : σSphere (P k).goodDirs + σSphere ((P k).goodDirs)ᶜ = 1 := by
      rw [measure_add_measure_compl (goodDirs_isOpen_and_measure_one (P k)).1.measurableSet, measure_univ]
    rw [(goodDirs_isOpen_and_measure_one (P k)).2.1] at hsum
    by_contra hne
    have hgt : (1 : ℝ≥0∞) < 1 + σSphere ((P k).goodDirs)ᶜ := ENNReal.lt_add_right ENNReal.one_ne_top hne
    rw [hsum] at hgt; exact lt_irrefl 1 hgt
  let I_S : ℝ := ∫ u : S2, supportFn S u.1 ∂σSphere
  have hIS_lt : 8 * I_S < C := by linarith
  have hIS_nonneg : 0 ≤ I_S := integral_nonneg fun u => by
    have := inner_le_supportFn hS.isCompact (interior_subset hS0) u.1; rwa [inner_zero_left] at this
  have hS_int : Integrable (fun u : S2 => supportFn S u.1) σSphere :=
    ((supportFn_continuous hS.isCompact hS.nonempty).comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let F : ℕ → S2 → ℝ≥0∞ := fun k w => ENNReal.ofReal (polytopeShadowVar (P k) S w)
  have hF_meas : ∀ k, Measurable (F k) := fun k =>
    ENNReal.continuous_ofReal.measurable.comp (polytopeShadowVar_measurable (P k) S)
  have hF_lint : ∀ k, ∫⁻ w : S2, F k w ∂σSphere ≤ ENNReal.ofReal ((1 + ε k) ^ 2 * (8 * I_S)) := by
    intro k
    rw [polytope_avg_shadow_length (P k) S]
    apply ENNReal.ofReal_le_ofReal
    obtain ⟨hg_le, hsupp_le⟩ := outer_polytope_comparisons' hK hB (hε_pos k) (hKsub k) (hPsub k)
    have hsum_le : (1 / Real.pi) * ∑ e ∈ (P k).edgeFinset,
        gauge S ((P k).edgeQ e - (P k).edgeP e) * (P k).dihedralAngle e.1 e.2 ≤
        (1 + ε k) * ((1 / Real.pi) * ∑ e ∈ (P k).edgeFinset,
          ‖(P k).edgeQ e - (P k).edgeP e‖ * (P k).dihedralAngle e.1 e.2) := by
      have hpi_nn : (0 : ℝ) ≤ 1 / Real.pi := by positivity
      calc (1 / Real.pi) * ∑ e ∈ (P k).edgeFinset,
              gauge S ((P k).edgeQ e - (P k).edgeP e) * (P k).dihedralAngle e.1 e.2
          ≤ (1 / Real.pi) * ∑ e ∈ (P k).edgeFinset,
              ((1 + ε k) * ‖(P k).edgeQ e - (P k).edgeP e‖) * (P k).dihedralAngle e.1 e.2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => ?_) hpi_nn
            exact mul_le_mul_of_nonneg_right (hg_le _) (Real.arccos_nonneg _)
        _ = (1 + ε k) * ((1 / Real.pi) * ∑ e ∈ (P k).edgeFinset,
              ‖(P k).edgeQ e - (P k).edgeP e‖ * (P k).dihedralAngle e.1 e.2) := by
            simp_rw [mul_assoc, ← Finset.mul_sum]; ring
    have hSP_body : IsConvexBody (halvedDiff (P k).carrier) := halvedDiff_isConvexBody (P k).carrier_isConvexBody
    have hSP_int : Integrable (fun u : S2 => supportFn (halvedDiff (P k).carrier) u.1) σSphere :=
      ((supportFn_continuous hSP_body.isCompact hSP_body.nonempty).comp continuous_subtype_val).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_le : ∫ u : S2, supportFn (halvedDiff (P k).carrier) u.1 ∂σSphere ≤ (1 + ε k) * I_S := by
      calc ∫ u : S2, supportFn (halvedDiff (P k).carrier) u.1 ∂σSphere
          ≤ ∫ u : S2, (1 + ε k) * supportFn S u.1 ∂σSphere :=
            integral_mono hSP_int (hS_int.const_mul (1 + ε k)) fun u => hsupp_le u.1
        _ = (1 + ε k) * I_S := integral_const_mul (1 + ε k) _
    calc (1 / Real.pi) * ∑ e ∈ (P k).edgeFinset,
            gauge S ((P k).edgeQ e - (P k).edgeP e) * (P k).dihedralAngle e.1 e.2
        ≤ (1 + ε k) * ((1 / Real.pi) * ∑ e ∈ (P k).edgeFinset,
            ‖(P k).edgeQ e - (P k).edgeP e‖ * (P k).dihedralAngle e.1 e.2) := hsum_le
      _ = (1 + ε k) * (8 * ∫ u : S2, supportFn (halvedDiff (P k).carrier) u.1 ∂σSphere) := by
            rw [polytope_euclid_meanWidth_identity (P k)]
      _ ≤ (1 + ε k) * (8 * ((1 + ε k) * I_S)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_le (by norm_num)) (h1ε_pos k).le
      _ = (1 + ε k) ^ 2 * (8 * I_S) := by ring
  have hfatou : ∫⁻ w : S2, Filter.liminf (fun k => F k w) atTop ∂σSphere ≤ ENNReal.ofReal (8 * I_S) := by
    have h1 : ∫⁻ w : S2, Filter.liminf (fun k => F k w) atTop ∂σSphere ≤
        Filter.liminf (fun k => ∫⁻ w : S2, F k w ∂σSphere) atTop := lintegral_liminf_le hF_meas
    have hlim_rhs : Tendsto (fun k => ENNReal.ofReal ((1 + ε k) ^ 2 * (8 * I_S))) atTop
        (𝓝 (ENNReal.ofReal (8 * I_S))) := by
      have hreal : Tendsto (fun k => (1 + ε k) ^ 2 * (8 * I_S)) atTop (𝓝 (8 * I_S)) := by
        have hε_lim : Tendsto ε atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
        have h1ε_lim : Tendsto (fun k => 1 + ε k) atTop (𝓝 (1 : ℝ)) := by
          simpa using tendsto_const_nhds.add hε_lim
        simpa using (h1ε_lim.pow 2).mul_const (8 * I_S)
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
    have h2 : Filter.liminf (fun k => ∫⁻ w : S2, F k w ∂σSphere) atTop ≤ ENNReal.ofReal (8 * I_S) := by
      rw [← hlim_rhs.liminf_eq]
      exact Filter.liminf_le_liminf (Eventually.of_forall hF_lint)
    exact h1.trans h2
  let M : ℝ := (8 * I_S + C) / 2
  have hM_gt : 8 * I_S < M := by dsimp only [M]; linarith
  have hM_lt : M < C := by dsimp only [M]; linarith
  have hM_pos : 0 < M := by linarith
  have hex_w : ∃ w ∈ Ω, Filter.liminf (fun k => F k w) atTop < ENNReal.ofReal M := by
    by_contra hno; push Not at hno
    have hae : ∀ᵐ w ∂σSphere, ENNReal.ofReal M ≤ Filter.liminf (fun k => F k w) atTop := by
      filter_upwards [ae_iff.mpr hΩ_compl_zero] with w hw; exact hno w hw
    have hle : ENNReal.ofReal M ≤ ∫⁻ w : S2, Filter.liminf (fun k => F k w) atTop ∂σSphere := by
      calc ENNReal.ofReal M = ∫⁻ _ : S2, ENNReal.ofReal M ∂σSphere := by rw [lintegral_const, measure_univ, mul_one]
        _ ≤ ∫⁻ w : S2, Filter.liminf (fun k => F k w) atTop ∂σSphere := lintegral_mono_ae hae
    exact (lt_of_le_of_lt (hle.trans hfatou) ((ENNReal.ofReal_lt_ofReal_iff hM_pos).mpr hM_gt)).false
  obtain ⟨w, hwΩ, hw_liminf⟩ := hex_w
  have hwK : w ∈ segmentFreeSet K := hwΩ.1
  have hwP : ∀ k, w ∈ (P k).goodDirs := fun k => (mem_iInter.mp hwΩ.2) k
  obtain ⟨e1, e2, horth⟩ := exists_orthonormalPair_perp w
  refine ⟨w, e1, e2, hwK, horth, ?_, ?_⟩
  · let γ : ℝ → R3 := radialShadowCurve K w.1 e1 e2
    have hspec := radialShadowCurve_spec hK h0 hwK horth
    let D : Set (Perp w.1) := piW w.1 '' K
    have hDcomp : IsCompact D := hK.isCompact.image (piW w.1).continuous
    have h0D : (0 : Perp w.1) ∈ interior D := by rw [← piW_image_interior hK w]; exact ⟨0, h0, map_zero _⟩
    have he1_ne : e1 ≠ 0 := fun h => by have := horth.1; rw [h, norm_zero] at this; norm_num at this
    have hg1 : 0 < gauge D e1 := SegmentFreeAux.gauge_pos_of_ne_zero hDcomp h0D he1_ne
    have hg2 : 0 < gauge D (-e1) := SegmentFreeAux.gauge_pos_of_ne_zero hDcomp h0D (neg_ne_zero.mpr he1_ne)
    have hdiff_ne : γ Real.pi - γ 0 ≠ 0 := fun h0eq => by
      have hpi0 : piW w.1 (γ Real.pi) - piW w.1 (γ 0) = 0 := by rw [← map_sub, h0eq, map_zero]
      rw [(hspec.2.2.1 Real.pi).2, (hspec.2.2.1 0).2] at hpi0
      simp only [radialShadowProj, uVec, Real.cos_pi, Real.sin_pi, Real.cos_zero, Real.sin_zero,
        zero_smul, add_zero, one_smul, neg_smul] at hpi0
      have hcomb : -(((gauge D (-e1))⁻¹ + (gauge D e1)⁻¹) • e1) = 0 := by
        rw [add_smul, neg_add]; simpa [sub_eq_add_neg] using hpi0
      have hsum_pos : 0 < (gauge D (-e1))⁻¹ + (gauge D e1)⁻¹ := add_pos (inv_pos.mpr hg2) (inv_pos.mpr hg1)
      rw [← neg_smul] at hcomb
      exact (smul_ne_zero (neg_ne_zero.mpr hsum_pos.ne') he1_ne) hcomb
    have hgS_pos : 0 < gauge S (γ Real.pi - γ 0) := gauge_halvedDiff_pos hK hdiff_ne
    let t : Fin 2 → ℝ := ![0, Real.pi]
    have ht_mono : Monotone t := fun i j hij => by fin_cases i <;> fin_cases j <;> simp [t, Real.pi_pos.le] at hij ⊢
    have ht_mem : ∀ i : Fin 2, t i ∈ Set.Icc 0 (2 * Real.pi) := fun i => by
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, t, Matrix.cons_val_zero, Set.mem_Icc]
        exact ⟨le_rfl, by positivity⟩
      · simp only [Fin.mk_one, Fin.isValue, t, Matrix.cons_val_one, Matrix.cons_val_zero, Set.mem_Icc]
        exact ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
    have hstep := curveVar_sum_le S γ ht_mono ht_mem
    simp only [Fin.sum_univ_one, Fin.succ_zero_eq_one, Fin.castSucc_zero, t,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hstep
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hgS_pos) hstep
  · have hconv : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        Tendsto (fun k => radialShadowCurve (P k).carrier w.1 e1 e2 θ) atTop
          (𝓝 (radialShadowCurve K w.1 e1 e2 θ)) :=
      fun θ _ => radialShadowCurve_tendsto_of_outer_polytopes' hK h0 hKsub hPsub hwK hwP horth θ
    have hlsc := curveVar_le_liminf hS hS0 hconv
    have hvar_eq : (fun k => curveVar S (radialShadowCurve (P k).carrier w.1 e1 e2) 0 (2 * Real.pi)) =
        fun k => F k w := funext fun k => polytope_shadowCurve_var (P k) (hwP k) horth hS hS0 hSsym
    rw [hvar_eq] at hlsc
    exact lt_of_le_of_lt hlsc (hw_liminf.trans ((ENNReal.ofReal_lt_ofReal_iff hC).mpr hM_lt))

/-- **Theorem 3 (Low Mean-Width Asymmetric 7-Illumination & 7-Covering)**:
Every compact convex body `K ⊂ ℝ³` (`0 ∈ int K`) whose halved difference body `S = ½(K - K)`
contains the unit ball `B³` and satisfies `∫_{S²} h_S dσ̃ < 5 / 4` admits a segment-free direction
`w*` with `L_S(Σ(K, w*)) < 10`, hence is illuminated by 7 directions and covered by 7 uniform
smaller positive homothets. -/
theorem hadwiger_3d_low_mean_width_illumination
    {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    (hB : Metric.closedBall (0 : R3) 1 ⊆ halvedDiff K)
    (hmean : ∫ u : S2, supportFn (halvedDiff K) u.1 ∂σSphere < 5 / 4) :
    ∃ d : Fin 7 → R3, (∀ i, d i ≠ 0) ∧ IlluminatesBoundary K d := by
  obtain ⟨w, e1, e2, hw, horth, hlen_pos, hlen_lt10⟩ :=
    exists_short_shadow_boundary_of_bound hK h0 hB (C := 10) (by norm_num) (by linarith)
  let S : Set R3 := halvedDiff K
  have hS : IsConvexBody S := halvedDiff_isConvexBody hK
  have hS0 : (0 : R3) ∈ interior S := zero_mem_interior_halvedDiff hK
  let γ : ℝ → R3 := radialShadowCurve K w.1 e1 e2
  have hspec := radialShadowCurve_spec hK h0 hw horth
  have hfin : curveVar S γ 0 (2 * Real.pi) < ⊤ := hlen_lt10.trans (ENNReal.ofReal_lt_top)
  let V : ℝ → ℝ := fun θ => (curveVar S γ 0 θ).toReal
  let L : ℝ := V (2 * Real.pi)
  have hV0 : V 0 = 0 := by simp [V, curveVar_self]
  have hL_eq : ENNReal.ofReal L = curveVar S γ 0 (2 * Real.pi) := ENNReal.ofReal_toReal hfin.ne
  have hL_pos : 0 < L := by
    by_contra hle; push Not at hle
    exact hlen_pos.ne' (by rw [← hL_eq, ENNReal.ofReal_eq_zero.mpr hle])
  have hL_lt10 : L < 10 := by
    rw [← hL_eq] at hlen_lt10
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp hlen_lt10
  obtain ⟨hV_cont, hV_mono⟩ := curveVar_continuousOn hS hS0 hspec.1.continuousOn hfin
  have h2pi_nonneg : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hex_s : ∀ i : Fin 6, ∃ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      V t = (i.val : ℝ) * L / 5 ∧ (i.val = 0 → t = 0) ∧ (i.val = 5 → t = 2 * Real.pi) := by
    intro i
    by_cases hi0 : i.val = 0
    · exact ⟨0, ⟨le_rfl, h2pi_nonneg⟩, by simp [hi0, hV0], fun _ => rfl, fun h => by omega⟩
    · by_cases hi5 : i.val = 5
      · refine ⟨2 * Real.pi, ⟨h2pi_nonneg, le_rfl⟩, ?_, fun h => by omega, fun _ => rfl⟩
        simp only [hi5, Nat.cast_ofNat]; dsimp only [L]; ring
      · have hy_mem : (i.val : ℝ) * L / 5 ∈ Set.Icc (V 0) (V (2 * Real.pi)) := by
          rw [hV0]
          have hi_le : (i.val : ℝ) ≤ 5 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
          exact ⟨by positivity, by nlinarith⟩
        obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc h2pi_nonneg hV_cont hy_mem
        exact ⟨t, ht_mem, ht_eq, fun h => absurd h hi0, fun h => absurd h hi5⟩
  choose s hs_mem hs_val hs0 hs5 using hex_s
  have hs_zero : s 0 = 0 := hs0 0 rfl
  have hs_five : s ⟨5, by decide⟩ = 2 * Real.pi := hs5 ⟨5, by decide⟩ rfl
  have hs_strict : ∀ i : Fin 5, s i.castSucc < s i.succ := fun i => by
    by_contra hle; push Not at hle
    have hVm : V (s i.succ) ≤ V (s i.castSucc) := hV_mono (hs_mem i.succ) (hs_mem i.castSucc) hle
    rw [hs_val i.succ, hs_val i.castSucc] at hVm
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one] at hVm
    linarith
  have hillum_arc : ∀ i : Fin 5, ∃ u : R3, ∀ θ ∈ Set.Icc (s i.castSucc) (s i.succ), Illuminates K u (γ θ) := by
    intro i
    have hvar_lt2 : curveVar S γ (s i.castSucc) (s i.succ) < 2 := by
      have hadd := curveVar_add hS hS0 γ (hs_mem i.castSucc).1 (hs_strict i).le
      have hfin_left : curveVar S γ 0 (s i.castSucc) ≠ ⊤ :=
        ((curveVar_mono_subinterval S γ le_rfl (hs_mem i.castSucc).2).trans_lt hfin).ne
      have hfin_mid : curveVar S γ (s i.castSucc) (s i.succ) ≠ ⊤ :=
        ((curveVar_mono_subinterval S γ (hs_mem i.castSucc).1 (hs_mem i.succ).2).trans_lt hfin).ne
      have hdiff : (curveVar S γ (s i.castSucc) (s i.succ)).toReal = L / 5 := by
        have h1 : V (s i.succ) = V (s i.castSucc) + (curveVar S γ (s i.castSucc) (s i.succ)).toReal := by
          dsimp only [V]; rw [hadd, ENNReal.toReal_add hfin_left hfin_mid]
        rw [hs_val i.succ, hs_val i.castSucc] at h1
        simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one] at h1
        linarith
      have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
      rw [← ENNReal.ofReal_toReal hfin_mid, hdiff, h2]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by linarith)
    exact illuminate_short_curve hK h0 (hs_strict i) hspec.1.continuousOn (fun θ _ => (hspec.2.2.1 θ).1.1) hvar_lt2
  choose u_arc hu_arc using hillum_arc
  have hw_ne : w.1 ≠ 0 := fun h => by
    have := mem_sphere_zero_iff_norm.mp w.2; rw [h, norm_zero] at this; norm_num at this
  let u : Fin 7 → R3 := fun j =>
    if h : j.val < 5 then u_arc ⟨j.val, h⟩
    else if j.val = 5 then w.1
    else -w.1
  have hu_ne : ∀ j : Fin 7, u j ≠ 0 := fun j => by
    dsimp only [u]; split_ifs with h1 h2
    · exact (hu_arc ⟨j.val, h1⟩ (s ⟨j.val, by omega⟩) ⟨le_rfl, (hs_strict ⟨j.val, h1⟩).le⟩).1
    · exact hw_ne
    · exact neg_ne_zero.mpr hw_ne
  refine ⟨u, hu_ne, fun x hx_fr => ?_⟩
  by_cases hxsb : x ∈ shadowBoundary K w.1
  · rw [← hspec.2.1] at hxsb
    obtain ⟨θ, hθ_mem, rfl⟩ := hxsb
    have hex_i : ∃ i : Fin 5, θ ∈ Set.Icc (s i.castSucc) (s i.succ) := by
      by_cases h1 : θ ≤ s ⟨1, by decide⟩
      · exact ⟨⟨0, by decide⟩, hs_zero ▸ hθ_mem.1, h1⟩
      · by_cases h2 : θ ≤ s ⟨2, by decide⟩
        · exact ⟨⟨1, by decide⟩, le_of_not_ge h1, h2⟩
        · by_cases h3 : θ ≤ s ⟨3, by decide⟩
          · exact ⟨⟨2, by decide⟩, le_of_not_ge h2, h3⟩
          · by_cases h4 : θ ≤ s ⟨4, by decide⟩
            · exact ⟨⟨3, by decide⟩, le_of_not_ge h3, h4⟩
            · exact ⟨⟨4, by decide⟩, le_of_not_ge h4, hs_five ▸ hθ_mem.2⟩
    obtain ⟨i, hi_mem⟩ := hex_i
    exact ⟨⟨i.val, by omega⟩, by simpa [u, i.isLt] using hu_arc i θ hi_mem⟩
  · rcases illuminate_outside_shadowBoundary hK w ⟨hx_fr, hxsb⟩ with hw1 | hw2
    · exact ⟨⟨5, by decide⟩, by simpa [u] using hw1⟩
    · exact ⟨⟨6, by decide⟩, by simpa [u] using hw2⟩

/-- **Theorem 3 (Covering Form, `c(K) ≤ 7`)**. -/
theorem hadwiger_3d_low_mean_width_c7
    {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    (hB : Metric.closedBall (0 : R3) 1 ⊆ halvedDiff K)
    (hmean : ∫ u : S2, supportFn (halvedDiff K) u.1 ∂σSphere < 5 / 4) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ v : Fin 7 → R3,
      K ⊆ ⋃ i : Fin 7, (fun x => r • x + v i) '' K := by
  obtain ⟨d, _, hill⟩ := hadwiger_3d_low_mean_width_illumination hK h0 hB hmean
  exact covering_of_illuminatesBoundary hK (by norm_num : 0 < 7) hill

end

end Asym7
end Hadwiger3D
