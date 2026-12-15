import Solution.Interfaces

open Set Metric Filter
open scoped Topology

namespace Hadwiger3D

noncomputable section

/-! ### Basic properties of convex bodies (Lemma 2.11) -/

lemma IsConvexBody.isCompact {C : Set R3} (hC : IsConvexBody C) : IsCompact C := hC.1

lemma IsConvexBody.convex {C : Set R3} (hC : IsConvexBody C) : Convex ℝ C := hC.2.1

lemma IsConvexBody.interior_nonempty {C : Set R3} (hC : IsConvexBody C) :
    (interior C).Nonempty := hC.2.2

lemma IsConvexBody.isClosed {C : Set R3} (hC : IsConvexBody C) : IsClosed C :=
  hC.1.isClosed

lemma IsConvexBody.isBounded {C : Set R3} (hC : IsConvexBody C) : Bornology.IsBounded C :=
  hC.1.isBounded

lemma IsConvexBody.nonempty {C : Set R3} (hC : IsConvexBody C) : C.Nonempty :=
  hC.2.2.mono interior_subset

lemma IsConvexBody.convex_interior {C : Set R3} (hC : IsConvexBody C) :
    Convex ℝ (interior C) :=
  hC.2.1.interior

/-- Lemma 2.11(i): If `C` is convex with `p ∈ int(C)` and `x ∈ closure C`, then for every
`t ∈ (0, 1]`, `(1 - t) • x + t • p ∈ int(C)`. -/
theorem convex_interior_segment {C : Set R3} (hC : Convex ℝ C) {p x : R3}
    (hp : p ∈ interior C) (hx : x ∈ closure C) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (1 - t) • x + t • p ∈ interior C :=
  hC.combo_closure_interior_mem_interior hx hp (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)

/-- Corollary of Lemma 2.11(i) when `x ∈ C`. -/
theorem convex_interior_segment_of_mem {C : Set R3} (hC : Convex ℝ C) {p x : R3}
    (hp : p ∈ interior C) (hx : x ∈ C) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (1 - t) • x + t • p ∈ interior C :=
  convex_interior_segment hC hp (subset_closure hx) ht0 ht1

/-- Lemma 2.11(ii) (closure of interior): For a convex body `C`, `closure (interior C) = C`. -/
theorem convexBody_closure_interior {C : Set R3} (hC : IsConvexBody C) :
    closure (interior C) = C := by
  rw [hC.convex.closure_interior_eq_closure_of_nonempty_interior hC.interior_nonempty,
    hC.isClosed.closure_eq]

/-- Lemma 2.11(ii) (frontier): For a convex body `C`, `frontier C = C \ interior C`. -/
theorem convexBody_frontier_eq {C : Set R3} (hC : IsConvexBody C) :
    frontier C = C \ interior C := by
  rw [frontier, hC.isClosed.closure_eq]

/-- Lemma 2.11(ii) (compactness & nonemptiness of frontier): For a convex body `C`,
`frontier C` is compact and nonempty. -/
theorem convexBody_frontier_compact_nonempty {C : Set R3} (hC : IsConvexBody C) :
    IsCompact (frontier C) ∧ (frontier C).Nonempty := by
  refine ⟨hC.isCompact.of_isClosed_subset isClosed_frontier (by rw [convexBody_frontier_eq hC]; exact sdiff_subset), ?_⟩
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hopen : IsOpen C := by
    have hsub : C ⊆ interior C := by
      intro x hx
      by_contra hnot
      have : x ∈ frontier C := by
        rw [convexBody_frontier_eq hC]
        exact ⟨hx, hnot⟩
      rw [hne] at this
      exact this
    exact interior_eq_iff_isOpen.mp (subset_antisymm interior_subset hsub)
  have hclopen : IsClopen C := ⟨hC.isClosed, hopen⟩
  rcases isClopen_iff.mp hclopen with hCempty | hCuniv
  · exact hC.nonempty.ne_empty hCempty
  · obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall (0 : R3)
    let e0 : R3 := EuclideanSpace.single 0 1
    have he0 : ‖e0‖ = 1 := by simp [e0]
    let y : R3 := (|R| + 1) • e0
    have hy : y ∈ C := by rw [hCuniv]; trivial
    have hle : ‖y‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR hy
    have hy_norm : ‖y‖ = |R| + 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), he0, mul_one]
    linarith [le_abs_self R]

/-- Invertible affine image of a convex body is a convex body. -/
theorem IsConvexBody.affine_image {K : Set R3} (hK : IsConvexBody K)
    (A : R3 ≃L[ℝ] R3) (b : R3) :
    IsConvexBody ((fun x => A x + b) '' K) := by
  let f : R3 ≃ₜ R3 := A.toHomeomorph.trans (Homeomorph.addRight b)
  have hf_eq : (fun x => A x + b) = f := rfl
  refine ⟨hK.isCompact.image f.continuous, ?_, ?_⟩
  · have hlin : Convex ℝ (A '' K) := hK.convex.linear_image A.toLinearMap
    simpa [Set.image_image, Function.comp, add_comm] using hlin.translate b
  · rw [hf_eq, ← f.image_interior]
    exact hK.interior_nonempty.image f

/-- Translation of a convex body is a convex body. -/
theorem IsConvexBody.translate {K : Set R3} (hK : IsConvexBody K) (b : R3) :
    IsConvexBody ((fun x => x + b) '' K) := by
  simpa using hK.affine_image (ContinuousLinearEquiv.refl ℝ R3) b

/-! ### Separation and supporting hyperplanes (Lemma 2.12) -/

/-- Lemma 2.12(i): Closest-point separation in a finite-dimensional real inner-product space. -/
theorem exists_closest_point_sep {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {Q : Set V} (hQ_ne : Q.Nonempty) (hQ_closed : IsClosed Q)
    (hQ_conv : Convex ℝ Q) {y₀ : V} (hy₀ : y₀ ∉ Q) :
    ∃ q₀ ∈ Q, (∀ q ∈ Q, ‖y₀ - q₀‖ ≤ ‖y₀ - q‖) ∧
      y₀ - q₀ ≠ 0 ∧ ∀ q ∈ Q, inner ℝ (y₀ - q₀) q ≤ inner ℝ (y₀ - q₀) y₀ - ‖y₀ - q₀‖ ^ 2 := by
  obtain ⟨q₁, hq₁⟩ := hQ_ne
  let R : ℝ := ‖y₀ - q₁‖
  let Q₀ : Set V := Q ∩ Metric.closedBall y₀ R
  have hQ₀_compact : IsCompact Q₀ := (isCompact_closedBall y₀ R).inter_left hQ_closed
  have hQ₀_ne : Q₀.Nonempty := ⟨q₁, hq₁, by simp [Metric.mem_closedBall, dist_eq_norm, R, norm_sub_rev]⟩
  have hcont : ContinuousOn (fun q : V => ‖y₀ - q‖) Q₀ :=
    (continuous_const.sub continuous_id).norm.continuousOn
  obtain ⟨q₀, hq₀_mem, hq₀_min⟩ := hQ₀_compact.exists_isMinOn hQ₀_ne hcont
  have hq₀ : q₀ ∈ Q := hq₀_mem.1
  have hmin : ∀ q ∈ Q, ‖y₀ - q₀‖ ≤ ‖y₀ - q‖ := by
    intro q hq
    by_cases hqR : ‖y₀ - q‖ ≤ R
    · exact hq₀_min ⟨hq, by simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hqR⟩
    · push Not at hqR
      have hq₀R : ‖y₀ - q₀‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hq₀_mem.2
      exact hq₀R.trans hqR.le
  set w : V := y₀ - q₀
  have hw_ne : w ≠ 0 := by
    intro h0
    have : y₀ = q₀ := sub_eq_zero.mp h0
    exact hy₀ (this ▸ hq₀)
  refine ⟨q₀, hq₀, hmin, hw_ne, ?_⟩
  intro q hq
  have hinner_le : inner ℝ w (q - q₀) ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hdiff_sq : ∀ t : ℝ, 0 < t → t < 1 →
        2 * inner ℝ w (q - q₀) ≤ t * ‖q - q₀‖ ^ 2 := by
      intro t ht0 ht1
      have hqt : (1 - t) • q₀ + t • q ∈ Q :=
        hQ_conv hq₀ hq (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
      have hle : ‖w‖ ≤ ‖y₀ - ((1 - t) • q₀ + t • q)‖ := hmin _ hqt
      have hvec : y₀ - ((1 - t) • q₀ + t • q) = w - t • (q - q₀) := by
        simp only [w, sub_smul, one_smul, smul_sub]
        abel
      rw [hvec] at hle
      have hsq : ‖w‖ ^ 2 ≤ ‖w - t • (q - q₀)‖ ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg w, norm_nonneg (w - t • (q - q₀))]) hle
      rw [norm_sub_sq_real w (t • (q - q₀)), inner_smul_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht0, mul_pow] at hsq
      have h1 : 2 * t * inner ℝ w (q - q₀) ≤ t ^ 2 * ‖q - q₀‖ ^ 2 := by linarith
      have h2 : t * (2 * inner ℝ w (q - q₀)) ≤ t * (t * ‖q - q₀‖ ^ 2) := by
        calc t * (2 * inner ℝ w (q - q₀)) = 2 * t * inner ℝ w (q - q₀) := by ring
        _ ≤ t ^ 2 * ‖q - q₀‖ ^ 2 := h1
        _ = t * (t * ‖q - q₀‖ ^ 2) := by ring
      exact le_of_mul_le_mul_left h2 ht0
    set M : ℝ := ‖q - q₀‖ ^ 2 + 1
    have hM_pos : 0 < M := by positivity
    let t : ℝ := min (1 / 2) (inner ℝ w (q - q₀) / M)
    have ht0 : 0 < t := lt_min (by norm_num) (div_pos hpos hM_pos)
    have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have htM : t ≤ inner ℝ w (q - q₀) / M := min_le_right _ _
    have hbound := hdiff_sq t ht0 ht1
    have hmul : t * ‖q - q₀‖ ^ 2 ≤ inner ℝ w (q - q₀) := by
      calc t * ‖q - q₀‖ ^ 2 ≤ (inner ℝ w (q - q₀) / M) * M := by
            apply mul_le_mul htM (by simp [M]) (sq_nonneg _) (div_nonneg hpos.le hM_pos.le)
      _ = inner ℝ w (q - q₀) := div_mul_cancel₀ _ hM_pos.ne'
    linarith
  have hsub : inner ℝ w q - inner ℝ w q₀ = inner ℝ w (q - q₀) := by
    rw [inner_sub_right]
  have hwy : inner ℝ w y₀ - inner ℝ w q₀ = ‖w‖ ^ 2 := by
    rw [← inner_sub_right, ← real_inner_self_eq_norm_sq]
  linarith

/-- Lemma 2.12(i) (strict separating vector form). -/
theorem exists_strict_separating_vector {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {Q : Set V} (hQ_ne : Q.Nonempty) (hQ_closed : IsClosed Q)
    (hQ_conv : Convex ℝ Q) {y₀ : V} (hy₀ : y₀ ∉ Q) :
    ∃ w : V, w ≠ 0 ∧ ∀ q ∈ Q, inner ℝ w q ≤ inner ℝ w y₀ - ‖w‖ ^ 2 := by
  obtain ⟨q₀, _, _, hw_ne, hsep⟩ := exists_closest_point_sep hQ_ne hQ_closed hQ_conv hy₀
  exact ⟨y₀ - q₀, hw_ne, hsep⟩

/-- Lemma 2.12(ii): Existence of a unit outward supporting normal at any boundary point of a
convex body. -/
theorem exists_supporting_normal {C : Set R3} (hC : IsConvexBody C) {x₀ : R3}
    (hx₀ : x₀ ∈ frontier C) :
    ∃ n : R3, ‖n‖ = 1 ∧ ∀ x ∈ C, inner ℝ n x ≤ inner ℝ n x₀ := by
  have hx₀_not_int : x₀ ∉ interior C := hx₀.2
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hC.convex_interior isOpen_interior hx₀_not_int
  let v : R3 := (InnerProductSpace.toDual ℝ R3).symm f
  have hv_apply : ∀ z : R3, inner ℝ v z = f z := fun z => by
    simp [v]
  obtain ⟨p, hp⟩ := hC.interior_nonempty
  have hv_ne : v ≠ 0 := by
    intro h0
    have hlt := hf p hp
    rw [← hv_apply, ← hv_apply, h0, inner_zero_left, inner_zero_left] at hlt
    exact lt_irrefl 0 hlt
  have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
      inv_mul_cancel₀ hnorm_pos.ne']
  · have h_on_int : ∀ x ∈ interior C, inner ℝ (‖v‖⁻¹ • v) x ≤ inner ℝ (‖v‖⁻¹ • v) x₀ := by
      intro x hx
      rw [inner_smul_left, inner_smul_left]
      simp only [RCLike.conj_to_real]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hnorm_pos.le)
      rw [hv_apply, hv_apply]
      exact (hf x hx).le
    intro x hx
    rw [← convexBody_closure_interior hC] at hx
    have hcont : Continuous (fun z : R3 => inner ℝ (‖v‖⁻¹ • v) z) :=
      continuous_const.inner continuous_id
    exact le_on_closure h_on_int hcont.continuousOn continuousOn_const hx

end

end Hadwiger3D
