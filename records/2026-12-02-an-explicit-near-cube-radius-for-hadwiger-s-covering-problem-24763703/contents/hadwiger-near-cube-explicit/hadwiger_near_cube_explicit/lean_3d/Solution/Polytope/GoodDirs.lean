import Solution.Polytope.Combinatorics

open Set Metric
open scoped Topology

namespace Hadwiger3D

noncomputable section

/-- Orthogonal projection `π_w` maps interiors into interiors (it is an open map onto `Perp w`). -/
lemma piW_image_interior_subset (w : R3) (K : Set R3) :
    piW w '' interior K ⊆ interior (piW w '' K) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx ⊢
  rcases hx with ⟨r, hr, hball⟩
  refine ⟨r, hr, fun z hz => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hz
  let y : R3 := x + ((z : R3) - (piW w x : R3))
  have hy : y ∈ K := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : y - x = (z : R3) - (piW w x : R3) := by simp [y]
    rw [hsub]
    exact hz
  refine ⟨y, hy, ?_⟩
  have hpi_z : piW w (z : R3) = z := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self z
  have hpi_x : piW w (piW w x : R3) = piW w x :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (piW w x)
  simp only [y, map_add, map_sub, hpi_z, hpi_x, add_sub_cancel]

/-- `piW w w = 0`. -/
lemma polytope_piW_self (w : R3) : piW w w = 0 := by
  rw [piW, Submodule.orthogonalProjectionOnto_eq_zero_iff]
  rw [Submodule.mem_orthogonal]
  intro u hu
  rw [real_inner_comm]
  exact (Submodule.mem_orthogonal _ _).mp hu w (Submodule.subset_span (mem_singleton w))

/-- For any `u ∈ Perp w` and `y : R3`, `⟨u, π_w y⟩ = ⟨u, y⟩`. -/
lemma inner_perp_piW (w : R3) (u : Perp w) (y : R3) :
    inner ℝ u (piW w y) = inner ℝ (u : R3) y := by
  change inner ℝ (u : R3) (piW w y : R3) = inner ℝ (u : R3) y
  have horth : y - (piW w y : R3) ∈ (Perp w)ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal y
  have h0 : inner ℝ (u : R3) (y - (piW w y : R3)) = 0 :=
    (Submodule.mem_orthogonal _ _).mp horth u.1 u.2
  rw [inner_sub_right] at h0
  linarith

/-- The edge-direction condition in `P.goodDirs` is automatically implied by `⟨n_i, w⟩ ≠ 0`
since every edge `e_{ij}` lies in the hyperplane `{⟨n_i, x⟩ = b_i}` orthogonal to `n_i`. -/
lemma IrredundantPolytope.mem_goodDirs_iff (P : IrredundantPolytope) (w : S2) :
    w ∈ P.goodDirs ↔ ∀ i : Fin P.M, inner ℝ (P.n i) w.1 ≠ 0 := by
  constructor
  · exact fun hw => hw.1
  · intro hw
    refine ⟨hw, ?_⟩
    intro i j p q hedge hseg ⟨t, ht⟩
    have hpq : p ≠ q := by
      rcases hedge.2 with ⟨p₀, q₀, hp₀q₀, hseg₀⟩
      intro heq
      subst heq
      have h1 : p₀ ∈ segment ℝ p p := hseg ▸ hseg₀.symm ▸ left_mem_segment ℝ p₀ q₀
      have h2 : q₀ ∈ segment ℝ p p := hseg ▸ hseg₀.symm ▸ right_mem_segment ℝ p₀ q₀
      rw [segment_same, mem_singleton_iff] at h1 h2
      exact hp₀q₀ (h1.trans h2.symm)
    have ht0 : t ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at ht
      exact hpq (sub_eq_zero.mp ht).symm
    have hp : p ∈ P.edgeSegment i j := hseg ▸ left_mem_segment ℝ p q
    have hq : q ∈ P.edgeSegment i j := hseg ▸ right_mem_segment ℝ p q
    have h0 : inner ℝ (P.n i) (q - p) = 0 := by
      rw [inner_sub_right, hq.2.1, hp.2.1, sub_self]
    rw [ht, inner_smul_right] at h0
    exact hw i ((mul_eq_zero.mp h0).resolve_left ht0)

/-- Lemma 6.4(i), part 1: `P.goodDirs` is open in `S²`. -/
lemma IrredundantPolytope.goodDirs_isOpen (P : IrredundantPolytope) :
    IsOpen P.goodDirs := by
  have heq : P.goodDirs = ⋂ i : Fin P.M, {w : S2 | inner ℝ (P.n i) w.1 ≠ 0} := by
    ext w; simp [P.mem_goodDirs_iff]
  rw [heq]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_ne.preimage (continuous_const.inner continuous_subtype_val)

/-- Complement of `P.goodDirs` is the finite union of the facet great circles. -/
lemma IrredundantPolytope.goodDirs_compl (P : IrredundantPolytope) :
    P.goodDirsᶜ = ⋃ i : Fin P.M, {w : S2 | inner ℝ (P.n i) w.1 = 0} := by
  ext w
  simp [P.mem_goodDirs_iff]

/-- Lemma 6.4(i), part 3: every good direction is segment-free for `P.carrier`. -/
lemma IrredundantPolytope.goodDirs_subset_segmentFreeSet (P : IrredundantPolytope) :
    P.goodDirs ⊆ segmentFreeSet P.carrier := by
  intro w hw a ha b hb hab hseg ⟨t, ht⟩
  have ht0 : t ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at ht
    exact hab (sub_eq_zero.mp ht).symm
  let z : R3 := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
  have hz_seg : z ∈ segment ℝ a b :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  have hz_fr : z ∈ frontier P.carrier := hseg hz_seg
  rw [P.mem_frontier_iff] at hz_fr
  rcases hz_fr.2 with ⟨i, hi⟩
  have haP : a ∈ P.carrier := (P.mem_frontier_iff a).mp ha |>.1
  have hbP : b ∈ P.carrier := (P.mem_frontier_iff b).mp hb |>.1
  simp only [z, inner_add_right, inner_smul_right] at hi
  have hai : inner ℝ (P.n i) a = P.b i := by linarith [haP i, hbP i]
  have hbi : inner ℝ (P.n i) b = P.b i := by linarith [haP i, hbP i]
  have h0 : inner ℝ (P.n i) (b - a) = 0 := by rw [inner_sub_right, hbi, hai, sub_self]
  rw [ht, inner_smul_right] at h0
  exact ((P.mem_goodDirs_iff w).mp hw i) ((mul_eq_zero.mp h0).resolve_left ht0)

/-- The finite set of shadow edges `E_w` of `P` in direction `w`. -/
noncomputable def IrredundantPolytope.shadowEdges (P : IrredundantPolytope) (w : S2) :
    Finset (Fin P.M × Fin P.M) :=
  P.edgeFinset.filter (fun e => inner ℝ (P.n e.1) w.1 * inner ℝ (P.n e.2) w.1 < 0)

lemma IrredundantPolytope.mem_shadowEdges (P : IrredundantPolytope) (w : S2)
    (e : Fin P.M × Fin P.M) :
    e ∈ P.shadowEdges w ↔
      e ∈ P.edgeFinset ∧ inner ℝ (P.n e.1) w.1 * inner ℝ (P.n e.2) w.1 < 0 := by
  simp [IrredundantPolytope.shadowEdges]

/-- For a shadow edge `e ∈ E_w`, construct a nonzero outward supporting normal `nStar ∈ w⊥`
for `π_w(P)` that attains its strict positive maximum along `π_w(e_{ij})`. -/
lemma IrredundantPolytope.exists_perp_normal_of_shadowEdge (P : IrredundantPolytope) {w : S2}
    {e : Fin P.M × Fin P.M} (he : e ∈ P.shadowEdges w) :
    ∃ nStar : Perp w.1, nStar ≠ 0 ∧
      0 < inner ℝ nStar (piW w.1 (P.edgeP e)) ∧
      (∀ x ∈ P.edgeSegment e.1 e.2,
        inner ℝ nStar (piW w.1 x) = inner ℝ nStar (piW w.1 (P.edgeP e))) ∧
      (∀ y ∈ P.carrier,
        inner ℝ nStar (piW w.1 y) ≤ inner ℝ nStar (piW w.1 (P.edgeP e))) := by
  have he_edge : e ∈ P.edgeFinset := ((P.mem_shadowEdges w e).mp he).1
  have hneg : inner ℝ (P.n e.1) w.1 * inner ℝ (P.n e.2) w.1 < 0 :=
    ((P.mem_shadowEdges w e).mp he).2
  set s₁ : ℝ := inner ℝ (P.n e.1) w.1
  set s₂ : ℝ := inner ℝ (P.n e.2) w.1
  have hs₁ : s₁ ≠ 0 := fun h => by simp [h] at hneg
  have hs₂ : s₂ ≠ 0 := fun h => by simp [h] at hneg
  have ha : 0 < |s₂| := abs_pos.mpr hs₂
  have hb : 0 < |s₁| := abs_pos.mpr hs₁
  have hcancel : |s₂| * s₁ + |s₁| * s₂ = 0 := by
    rcases lt_or_gt_of_ne hs₁ with h1 | h1
    · have h2 : 0 < s₂ := by nlinarith
      rw [abs_of_pos h2, abs_of_neg h1]; ring
    · have h2 : s₂ < 0 := by nlinarith
      rw [abs_of_neg h2, abs_of_pos h1]; ring
  let v : R3 := |s₂| • P.n e.1 + |s₁| • P.n e.2
  have hv_mem : v ∈ Perp w.1 := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [Submodule.mem_span_singleton] at hu
    rcases hu with ⟨t, rfl⟩
    rw [real_inner_comm, inner_smul_right]
    have hvw : inner ℝ v w.1 = 0 := by
      simp only [v, inner_add_left, inner_smul_left, RCLike.conj_to_real]
      exact hcancel
    rw [hvw, mul_zero]
  let nStar : Perp w.1 := ⟨v, hv_mem⟩
  have hval : ∀ x ∈ P.edgeSegment e.1 e.2,
      inner ℝ nStar (piW w.1 x) = |s₂| * P.b e.1 + |s₁| * P.b e.2 := by
    intro x hx
    rw [inner_perp_piW]
    simp only [nStar, v, inner_add_left, inner_smul_left, RCLike.conj_to_real, hx.2.1, hx.2.2]
  have hpos : 0 < inner ℝ nStar (piW w.1 (P.edgeP e)) := by
    rw [hval (P.edgeP e) (P.edgeP_mem_edgeSegment he_edge)]
    exact add_pos (mul_pos ha (P.hb e.1)) (mul_pos hb (P.hb e.2))
  have hne0 : nStar ≠ 0 := by
    intro h0
    rw [h0, inner_zero_left] at hpos
    exact lt_irrefl 0 hpos
  refine ⟨nStar, hne0, hpos, ?_, ?_⟩
  · intro x hx
    rw [hval x hx, hval (P.edgeP e) (P.edgeP_mem_edgeSegment he_edge)]
  · intro y hy
    rw [hval (P.edgeP e) (P.edgeP_mem_edgeSegment he_edge), inner_perp_piW]
    simp only [nStar, v, inner_add_left, inner_smul_left, RCLike.conj_to_real]
    exact add_le_add (mul_le_mul_of_nonneg_left (hy e.1) ha.le)
      (mul_le_mul_of_nonneg_left (hy e.2) hb.le)

/-- Every shadow edge `e ∈ E_w` lies in `shadowBoundary P.carrier w.1`. -/
lemma IrredundantPolytope.edgeSegment_subset_shadowBoundary (P : IrredundantPolytope) {w : S2}
    {e : Fin P.M × Fin P.M} (he : e ∈ P.shadowEdges w) :
    P.edgeSegment e.1 e.2 ⊆ shadowBoundary P.carrier w.1 := by
  obtain ⟨nStar, hne0, _, hconst, hmax⟩ := P.exists_perp_normal_of_shadowEdge he
  intro x hx
  have hx_fr : x ∈ frontier P.carrier := by
    rw [P.mem_frontier_iff]
    exact ⟨hx.1, e.1, hx.2.1⟩
  have hcompD : IsCompact (piW w.1 '' P.carrier) := P.compact.image (piW w.1).continuous
  have hx_proj_fr : piW w.1 x ∈ frontier (piW w.1 '' P.carrier) := by
    rw [frontier, hcompD.isClosed.closure_eq, mem_sdiff]
    refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
    intro hint
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
    rcases hint with ⟨r, hr, hball⟩
    have hnpos : 0 < ‖nStar‖ := norm_pos_iff.mpr hne0
    let z' : Perp w.1 := piW w.1 x + (r / (2 * ‖nStar‖)) • nStar
    have hz'_mem : z' ∈ piW w.1 '' P.carrier := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : z' - piW w.1 x = (r / (2 * ‖nStar‖)) • nStar := by simp [z']
      rw [hsub, norm_smul, Real.norm_of_nonneg (div_nonneg hr.le (by positivity))]
      have : r / (2 * ‖nStar‖) * ‖nStar‖ = r / 2 := by field_simp
      rw [this]; linarith
    rcases hz'_mem with ⟨y, hyP, hyz⟩
    have hle := hmax y hyP
    rw [hyz, ← hconst x hx] at hle
    simp only [z', inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at hle
    have hpos : 0 < r / (2 * ‖nStar‖) * ‖nStar‖ ^ 2 := by positivity
    linarith
  exact ⟨hx_fr, hx_proj_fr⟩

/-- Helper: given `x ∈ P` and a direction `d` such that `⟨n_i, d⟩ < 0` for every `i ∈ I(x)`,
for sufficiently small `δ > 0` we have `x + δ • d ∈ interior P.carrier`. -/
private lemma IrredundantPolytope.exists_shift_mem_interior (P : IrredundantPolytope)
    {x d : R3} (hx : x ∈ P.carrier) (hd : ∀ i ∈ P.activeSet x, inner ℝ (P.n i) d < 0) :
    ∃ δ : ℝ, 0 < δ ∧ x + δ • d ∈ interior P.carrier := by
  have hper : ∀ i : Fin P.M, ∃ δ > 0, ∀ t : ℝ, 0 < t → t ≤ δ →
      inner ℝ (P.n i) (x + t • d) < P.b i := by
    intro i
    by_cases hi : i ∈ P.activeSet x
    · refine ⟨1, one_pos, fun t ht _ => ?_⟩
      rw [inner_add_right, inner_smul_right, (P.mem_activeSet x i).mp hi]
      have hneg := hd i hi
      nlinarith
    · have hlt : inner ℝ (P.n i) x < P.b i :=
        lt_of_le_of_ne (hx i) (fun h => hi ((P.mem_activeSet x i).mpr h))
      have hpos : 0 < P.b i - inner ℝ (P.n i) x := by linarith
      refine ⟨(P.b i - inner ℝ (P.n i) x) / (2 * (‖d‖ + 1)), div_pos hpos (by positivity),
        fun t ht htle => ?_⟩
      rw [inner_add_right, inner_smul_right]
      have hcs : inner ℝ (P.n i) d ≤ ‖d‖ :=
        (le_abs_self _).trans (by simpa [P.hn i] using abs_real_inner_le_norm (P.n i) d)
      have h1 : t * inner ℝ (P.n i) d ≤ t * (‖d‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) ht.le
      have h2 : t * (‖d‖ + 1) ≤ (P.b i - inner ℝ (P.n i) x) / 2 := by
        calc t * (‖d‖ + 1) ≤ (P.b i - inner ℝ (P.n i) x) / (2 * (‖d‖ + 1)) * (‖d‖ + 1) :=
              mul_le_mul_of_nonneg_right htle (by positivity)
          _ = (P.b i - inner ℝ (P.n i) x) / 2 := by field_simp
      linarith
  choose δf hδf_pos hδf using hper
  have hMpos : 0 < P.M := by have := P.hM; omega
  have hne : (Finset.univ : Finset (Fin P.M)).Nonempty := ⟨⟨0, hMpos⟩, Finset.mem_univ _⟩
  let δ := Finset.univ.inf' hne δf
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun i _ => hδf_pos i
  refine ⟨δ, hδ_pos, ?_⟩
  rw [P.mem_interior_iff]
  intro i
  exact hδf i δ hδ_pos (Finset.inf'_le δf (Finset.mem_univ i))

/-- Upper inclusion for `Σ(P, w)`: every shadow boundary point is either a vertex `∈ V(P)` or lies
in the relative interior of a shadow edge `e ∈ E_w`. -/
lemma IrredundantPolytope.shadowBoundary_subset_vertices_union_shadowEdges
    (P : IrredundantPolytope) {w : S2} (hw : w ∈ P.goodDirs) :
    shadowBoundary P.carrier w.1 ⊆
      P.vertices ∪ ⋃ e ∈ P.shadowEdges w, openSegment ℝ (P.edgeP e) (P.edgeQ e) := by
  intro x hx
  have hx_fr : x ∈ frontier P.carrier := hx.1
  have hx_proj_fr : piW w.1 x ∈ frontier (piW w.1 '' P.carrier) := hx.2
  have hx_P : x ∈ P.carrier := ((P.mem_frontier_iff x).mp hx_fr).1
  by_cases h3 : 3 ≤ (P.activeSet x).card
  · exact Or.inl ⟨hx_P, h3⟩
  · right
    have h1 : 1 ≤ (P.activeSet x).card := by
      rcases ((P.mem_frontier_iff x).mp hx_fr).2 with ⟨i, hi⟩
      exact Finset.card_pos.mpr ⟨i, (P.mem_activeSet x i).mpr hi⟩
    have hcard : (P.activeSet x).card = 1 ∨ (P.activeSet x).card = 2 := by omega
    rcases hcard with hc1 | hc2
    · -- Impossible: `|I(x)| = 1` gives an interior shift along `±w` with same projection!
      exfalso
      rcases Finset.card_eq_one.mp hc1 with ⟨i, hi_eq⟩
      have hne0 : inner ℝ (P.n i) w.1 ≠ 0 := (P.mem_goodDirs_iff w).mp hw i
      let s : ℝ := if 0 < inner ℝ (P.n i) w.1 then -1 else 1
      have hneg : inner ℝ (P.n i) (s • w.1) < 0 := by
        rw [inner_smul_right]
        by_cases hpos : 0 < inner ℝ (P.n i) w.1
        · simp [s, hpos]
        · simp only [s, if_neg hpos, one_mul]
          exact lt_of_le_of_ne (not_lt.mp hpos) hne0
      obtain ⟨δ, hδ_pos, hint⟩ := P.exists_shift_mem_interior hx_P (d := s • w.1) (fun k hk => by
        rw [hi_eq, Finset.mem_singleton] at hk; subst hk; exact hneg)
      have hpi : piW w.1 (x + δ • (s • w.1)) = piW w.1 x := by
        rw [map_add, map_smul, map_smul, polytope_piW_self, smul_zero, smul_zero, add_zero]
      have hmem_int : piW w.1 x ∈ interior (piW w.1 '' P.carrier) :=
        hpi ▸ piW_image_interior_subset w.1 P.carrier ⟨_, hint, rfl⟩
      exact hx_proj_fr.2 hmem_int
    · -- `|I(x)| = 2`: write `I(x) = {i, j}` with `i < j`
      rcases Finset.card_eq_two.mp hc2 with ⟨a, b, hab, hab_eq⟩
      have hor : (a < b ∧ P.activeSet x = {a, b}) ∨ (b < a ∧ P.activeSet x = {b, a}) := by
        rcases lt_or_gt_of_ne hab with h | h
        · exact Or.inl ⟨h, hab_eq⟩
        · exact Or.inr ⟨h, by rw [hab_eq, Finset.pair_comm]⟩
      obtain ⟨i, j, hij, hact⟩ : ∃ i j : Fin P.M, i < j ∧ P.activeSet x = {i, j} := by
        rcases hor with ⟨h, heq⟩ | ⟨h, heq⟩
        · exact ⟨a, b, h, heq⟩
        · exact ⟨b, a, h, heq⟩
      have hneg : inner ℝ (P.n i) w.1 * inner ℝ (P.n j) w.1 < 0 := by
        by_contra hnot
        push Not at hnot
        have hi0 : inner ℝ (P.n i) w.1 ≠ 0 := (P.mem_goodDirs_iff w).mp hw i
        have hj0 : inner ℝ (P.n j) w.1 ≠ 0 := (P.mem_goodDirs_iff w).mp hw j
        let s : ℝ := if 0 < inner ℝ (P.n i) w.1 then -1 else 1
        have hlt_i : inner ℝ (P.n i) (s • w.1) < 0 := by
          rw [inner_smul_right]
          by_cases hpos : 0 < inner ℝ (P.n i) w.1
          · simp [s, hpos]
          · simp only [s, if_neg hpos, one_mul]
            exact lt_of_le_of_ne (not_lt.mp hpos) hi0
        have hlt_j : inner ℝ (P.n j) (s • w.1) < 0 := by
          rw [inner_smul_right]
          by_cases hpos : 0 < inner ℝ (P.n i) w.1
          · simp only [s, if_pos hpos, neg_one_mul, Left.neg_neg_iff]
            have hge : 0 ≤ inner ℝ (P.n j) w.1 := nonneg_of_mul_nonneg_right hnot hpos
            exact lt_of_le_of_ne hge hj0.symm
          · simp only [s, if_neg hpos, one_mul]
            have hlt0 : inner ℝ (P.n i) w.1 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hi0
            have hle : inner ℝ (P.n j) w.1 ≤ 0 := nonpos_of_mul_nonneg_right hnot hlt0
            exact lt_of_le_of_ne hle hj0
        obtain ⟨δ, _, hint⟩ := P.exists_shift_mem_interior hx_P (d := s • w.1) (fun k hk => by
          rw [hact, Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl <;> assumption)
        have hpi : piW w.1 (x + δ • (s • w.1)) = piW w.1 x := by
          rw [map_add, map_smul, map_smul, polytope_piW_self, smul_zero, smul_zero, add_zero]
        have hmem_int : piW w.1 x ∈ interior (piW w.1 '' P.carrier) :=
          hpi ▸ piW_image_interior_subset w.1 P.carrier ⟨_, hint, rfl⟩
        exact hx_proj_fr.2 hmem_int
      obtain ⟨hedge, hopen⟩ := P.isEdge_of_activeSet_eq_pair hx_P hij hact
      refine mem_biUnion ?_ hopen
      exact (P.mem_shadowEdges w (i, j)).mpr ⟨hedge, hneg⟩

/-- For `w ∈ P.goodDirs` and `e ∈ P.edgeFinset`, the projected endpoints are distinct. -/
lemma IrredundantPolytope.piW_edgeP_ne_edgeQ (P : IrredundantPolytope) {w : S2}
    (hw : w ∈ P.goodDirs) {e : Fin P.M × Fin P.M} (he : e ∈ P.edgeFinset) :
    piW w.1 (P.edgeP e) ≠ piW w.1 (P.edgeQ e) := by
  intro heq
  have h0 : piW w.1 (P.edgeQ e - P.edgeP e) = 0 := by rw [map_sub, heq, sub_self]
  rw [piW, Submodule.orthogonalProjectionOnto_eq_zero_iff] at h0
  have hmem : P.edgeQ e - P.edgeP e ∈ Submodule.span ℝ ({w.1} : Set R3) := by
    have hclosed : (Submodule.span ℝ ({w.1} : Set R3))ᗮᗮ = Submodule.span ℝ ({w.1} : Set R3) :=
      Submodule.orthogonal_orthogonal _
    rwa [← hclosed]
  rw [Submodule.mem_span_singleton] at hmem
  rcases hmem with ⟨t, ht⟩
  exact hw.2 e.1 e.2 (P.edgeP e) (P.edgeQ e) ((P.mem_edgeFinset e).mp he)
    (P.edgeSegment_eq_segment he) ⟨t, ht.symm⟩

/-- For `w ∈ P.goodDirs` and `e ∈ P.shadowEdges w`, the projected endpoints `π_w(p_e)` and
`π_w(q_e)` are linearly independent in `w⊥`. -/
lemma IrredundantPolytope.piW_edge_linIndep (P : IrredundantPolytope) {w : S2}
    (hw : w ∈ P.goodDirs) {e : Fin P.M × Fin P.M} (he : e ∈ P.shadowEdges w) :
    ∀ a b : ℝ, a • piW w.1 (P.edgeP e) + b • piW w.1 (P.edgeQ e) = 0 → a = 0 ∧ b = 0 := by
  have he_edge : e ∈ P.edgeFinset := ((P.mem_shadowEdges w e).mp he).1
  obtain ⟨nStar, _, hpos, hconst, _⟩ := P.exists_perp_normal_of_shadowEdge he
  have hq_eq : inner ℝ nStar (piW w.1 (P.edgeQ e)) = inner ℝ nStar (piW w.1 (P.edgeP e)) :=
    hconst (P.edgeQ e) (P.edgeQ_mem_edgeSegment he_edge)
  intro a b hab
  have h0 := congrArg (fun z : Perp w.1 => inner ℝ nStar z) hab
  simp only [inner_add_right, inner_smul_right, inner_zero_right, hq_eq] at h0
  have hab0 : a + b = 0 := by
    have : (a + b) * inner ℝ nStar (piW w.1 (P.edgeP e)) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right hpos.ne'
  have hb : b = -a := by linarith
  rw [hb, neg_smul, ← sub_eq_add_neg, ← smul_sub] at hab
  have hsub_ne : piW w.1 (P.edgeP e) - piW w.1 (P.edgeQ e) ≠ 0 :=
    sub_ne_zero.mpr (P.piW_edgeP_ne_edgeQ hw he_edge)
  have ha0 : a = 0 := (smul_eq_zero.mp hab).resolve_right hsub_ne
  exact ⟨ha0, by linarith⟩

end

end Hadwiger3D
