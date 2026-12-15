import Solution.Prelims.Basic

open Set Metric Filter
open scoped Topology NNReal

namespace Hadwiger3D

noncomputable section

/-! ### Minkowski gauge of convex bodies (Lemma 2.13(i)-(ii)) -/

/-- A convex body containing `0` in its interior contains a small closed ball around `0`
and is contained in a large closed ball around `0`. -/
theorem convexBody_exists_balls {C : Set R3} (hC : IsConvexBody C) (h0 : (0 : R3) ∈ interior C) :
    ∃ r R : ℝ, 0 < r ∧ r ≤ R ∧ Metric.closedBall (0 : R3) r ⊆ C ∧
      C ⊆ Metric.closedBall (0 : R3) R := by
  obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  obtain ⟨R₀, hR₀⟩ := hC.isBounded.subset_closedBall (0 : R3)
  let r : ℝ := r₀ / 2
  let R : ℝ := max r R₀
  have hr : 0 < r := half_pos hr₀
  refine ⟨r, R, hr, le_max_left r R₀, ?_, ?_⟩
  · exact (Metric.closedBall_subset_ball (half_lt_self hr₀)).trans hball
  · exact hR₀.trans (Metric.closedBall_subset_closedBall (le_max_right r R₀))

/-- A convex body with `0 ∈ interior C` is absorbent. -/
lemma convexBody_absorbent {C : Set R3} (h0 : (0 : R3) ∈ interior C) : Absorbent ℝ C :=
  absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp h0)

/-- Lemma 2.13(i) (norm equivalence bounds): if `ball 0 r ⊆ C ⊆ closedBall 0 R`, then
`‖x‖ / R ≤ gauge C x ≤ ‖x‖ / r`. -/
theorem gauge_bounds_of_balls {C : Set R3} {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hball : Metric.ball (0 : R3) r ⊆ C) (hclosed : C ⊆ Metric.closedBall (0 : R3) R) (x : R3) :
    ‖x‖ / R ≤ gauge C x ∧ gauge C x ≤ ‖x‖ / r := by
  refine ⟨?_, ?_⟩
  · exact le_gauge_of_subset_closedBall ((absorbent_ball_zero hr).mono hball) hR.le hclosed
  · rw [le_div_iff₀ hr, mul_comm]
    exact mul_gauge_le_norm hball

/-- Lemma 2.13(i) (subadditivity): `gauge C (x + y) ≤ gauge C x + gauge C y`. -/
theorem convexBody_gauge_add_le {C : Set R3} (hC : IsConvexBody C) (h0 : (0 : R3) ∈ interior C)
    (x y : R3) :
    gauge C (x + y) ≤ gauge C x + gauge C y :=
  gauge_add_le hC.convex (convexBody_absorbent h0) x y

/-- Lemma 2.13(i) (positive homogeneity): `gauge C (α • x) = α * gauge C x` for `α ≥ 0`. -/
theorem convexBody_gauge_smul_of_nonneg (C : Set R3) {α : ℝ} (hα : 0 ≤ α) (x : R3) :
    gauge C (α • x) = α * gauge C x := by
  simpa [smul_eq_mul] using gauge_smul_of_nonneg (s := C) hα x

/-- Lemma 2.13(i) (Lipschitz continuity): if `ball 0 r ⊆ C`, then `gauge C` is `(1 / r)`-Lipschitz. -/
theorem convexBody_gauge_lipschitz {C : Set R3} (hC : IsConvexBody C) {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball (0 : R3) r ⊆ C) (x y : R3) :
    |gauge C x - gauge C y| ≤ (1 / r) * ‖x - y‖ := by
  let r' : ℝ≥0 := ⟨r, hr.le⟩
  have hr' : (0 : ℝ≥0) < r' := hr
  have hlip : LipschitzWith r'⁻¹ (gauge C) := hC.convex.lipschitzWith_gauge hr' hball
  have hdist := hlip.dist_le_mul x y
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_inv] at hdist
  change |gauge C x - gauge C y| ≤ r⁻¹ * ‖x - y‖ at hdist
  simpa [one_div] using hdist

/-- Continuity of `gauge C` for a convex body with `0 ∈ interior C`. -/
theorem convexBody_gauge_continuous {C : Set R3} (hC : IsConvexBody C)
    (h0 : (0 : R3) ∈ interior C) : Continuous (gauge C) :=
  continuous_gauge hC.convex (mem_interior_iff_mem_nhds.mp h0)

/-- Lemma 2.13(ii) (body characterization): `x ∈ C ↔ gauge C x ≤ 1`. -/
theorem mem_iff_gauge_le_one {C : Set R3} (hC : IsConvexBody C) (h0 : (0 : R3) ∈ interior C)
    (x : R3) :
    x ∈ C ↔ gauge C x ≤ 1 := by
  have h := gauge_le_one_iff_mem_closure hC.convex (mem_interior_iff_mem_nhds.mp h0) (x := x)
  rw [hC.isClosed.closure_eq] at h
  exact h.symm

/-- Lemma 2.13(ii) (interior characterization): `x ∈ interior C ↔ gauge C x < 1`. -/
theorem mem_interior_iff_gauge_lt_one {C : Set R3} (hC : IsConvexBody C)
    (h0 : (0 : R3) ∈ interior C) (x : R3) :
    x ∈ interior C ↔ gauge C x < 1 :=
  (gauge_lt_one_iff_mem_interior hC.convex (mem_interior_iff_mem_nhds.mp h0)).symm

/-- Lemma 2.13(ii) (frontier characterization): `x ∈ frontier C ↔ gauge C x = 1`. -/
theorem mem_frontier_iff_gauge_eq_one {C : Set R3} (hC : IsConvexBody C)
    (h0 : (0 : R3) ∈ interior C) (x : R3) :
    x ∈ frontier C ↔ gauge C x = 1 :=
  (gauge_eq_one_iff_mem_frontier hC.convex (mem_interior_iff_mem_nhds.mp h0)).symm

/-- For a convex body with `0 ∈ interior C`, `gauge C x > 0` whenever `x ≠ 0`. -/
theorem gauge_pos_of_ne_zero {C : Set R3} (hC : IsConvexBody C) (h0 : (0 : R3) ∈ interior C)
    {x : R3} (hx : x ≠ 0) :
    0 < gauge C x := by
  obtain ⟨r, R, hr, hrR, hball, hclosed⟩ := convexBody_exists_balls hC h0
  have hR : 0 < R := hr.trans_le hrR
  have hlb := (gauge_bounds_of_balls hr hR (Metric.ball_subset_closedBall.trans hball) hclosed x).1
  exact lt_of_lt_of_le (div_pos (norm_pos_iff.mpr hx) hR) hlb

/-- For a convex body with `0 ∈ interior C`, `gauge C x = 0 ↔ x = 0`. -/
theorem gauge_eq_zero_iff {C : Set R3} (hC : IsConvexBody C) (h0 : (0 : R3) ∈ interior C)
    (x : R3) :
    gauge C x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    exact (gauge_pos_of_ne_zero hC h0 hx).ne' h
  · rintro rfl
    exact gauge_zero

/-- Symmetry of the gauge for centrally symmetric sets. -/
theorem gauge_neg_of_symm {C : Set R3} (hsymm : ∀ x, x ∈ C ↔ -x ∈ C) (x : R3) :
    gauge C (-x) = gauge C x :=
  gauge_neg (fun y hy => (hsymm y).mp hy) x

/-- Difference symmetry of the gauge for centrally symmetric sets. -/
theorem gauge_sub_symm {C : Set R3} (hsymm : ∀ x, x ∈ C ↔ -x ∈ C) (x y : R3) :
    gauge C (x - y) = gauge C (y - x) := by
  rw [← neg_sub y x, gauge_neg_of_symm hsymm]

/-! ### Halved difference body (Lemma 2.13(iii)) -/

/-- `halvedDiff K` as the image of `K × K` under `(x, y) ↦ ½ (x - y)`. -/
lemma halvedDiff_eq_image (K : Set R3) :
    halvedDiff K = (fun p : R3 × R3 => (1 / 2 : ℝ) • (p.1 - p.2)) '' (K ×ˢ K) := by
  ext z
  simp only [halvedDiff, mem_ofPred_eq, mem_image, mem_prod, Prod.exists]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨x, y, ⟨hx, hy⟩, rfl⟩
  · rintro ⟨x, y, ⟨hx, hy⟩, rfl⟩
    exact ⟨x, hx, y, hy, rfl⟩

/-- `halvedDiff K` is centrally symmetric. -/
theorem halvedDiff_symm (K : Set R3) (z : R3) :
    z ∈ halvedDiff K ↔ -z ∈ halvedDiff K := by
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    refine ⟨y, hy, x, hx, ?_⟩
    rw [← smul_neg, neg_sub]
  · rintro ⟨x, hx, y, hy, h⟩
    refine ⟨y, hy, x, hx, ?_⟩
    have h' : z = -((1 / 2 : ℝ) • (x - y)) := by
      have := congrArg Neg.neg h
      simpa using this
    rw [h', ← smul_neg, neg_sub]

/-- `0 ∈ interior (halvedDiff K)` for any convex body `K`. -/
theorem zero_mem_interior_halvedDiff {K : Set R3} (hK : IsConvexBody K) :
    (0 : R3) ∈ interior (halvedDiff K) := by
  obtain ⟨p₀, hp₀⟩ := hK.interior_nonempty
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp₀)
  have hsub : Metric.ball (0 : R3) r ⊆ halvedDiff K := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hplus : p₀ + z ∈ K := hball (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
    have hminus : p₀ - z ∈ K := hball (by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
      exact hz)
    refine ⟨p₀ + z, hplus, p₀ - z, hminus, ?_⟩
    have hdiff : (p₀ + z) - (p₀ - z) = (2 : ℝ) • z := by
      rw [two_smul]
      abel
    rw [hdiff, smul_smul]
    norm_num
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (Metric.ball_mem_nhds 0 hr) hsub)

/-- Lemma 2.13(iii): `halvedDiff K` is a convex body for any convex body `K`. -/
theorem halvedDiff_isConvexBody {K : Set R3} (hK : IsConvexBody K) :
    IsConvexBody (halvedDiff K) := by
  let L : R3 × R3 →ₗ[ℝ] R3 :=
    { toFun := fun p => (1 / 2 : ℝ) • (p.1 - p.2)
      map_add' := fun p q => by
        simp only [Prod.fst_add, Prod.snd_add, add_sub_add_comm, smul_add]
      map_smul' := fun c p => by
        simp only [Prod.smul_fst, Prod.smul_snd, ← smul_sub, smul_comm c, RingHom.id_apply] }
  have himg : halvedDiff K = L '' (K ×ˢ K) := halvedDiff_eq_image K
  have hcont : Continuous (fun p : R3 × R3 => (1 / 2 : ℝ) • (p.1 - p.2)) :=
    ((continuous_const : Continuous fun _ : R3 × R3 => (1 / 2 : ℝ))).smul
      (continuous_fst.sub continuous_snd)
  refine ⟨?_, ?_, ⟨0, zero_mem_interior_halvedDiff hK⟩⟩
  · rw [halvedDiff_eq_image]
    exact (hK.isCompact.prod hK.isCompact).image hcont
  · rw [himg]
    exact (hK.convex.prod hK.convex).linear_image L

/-- Symmetry of the gauge of `halvedDiff K`. -/
theorem gauge_halvedDiff_neg (K : Set R3) (x : R3) :
    gauge (halvedDiff K) (-x) = gauge (halvedDiff K) x :=
  gauge_neg_of_symm (halvedDiff_symm K) x

/-- Difference symmetry of the gauge of `halvedDiff K`. -/
theorem gauge_halvedDiff_sub_symm (K : Set R3) (x y : R3) :
    gauge (halvedDiff K) (x - y) = gauge (halvedDiff K) (y - x) :=
  gauge_sub_symm (halvedDiff_symm K) x y

/-- Positivity of `gauge (halvedDiff K)` on nonzero vectors. -/
theorem gauge_halvedDiff_pos {K : Set R3} (hK : IsConvexBody K) {x : R3} (hx : x ≠ 0) :
    0 < gauge (halvedDiff K) x :=
  gauge_pos_of_ne_zero (halvedDiff_isConvexBody hK) (zero_mem_interior_halvedDiff hK) hx

/-- Definiteness of `gauge (halvedDiff K)`. -/
theorem gauge_halvedDiff_eq_zero_iff {K : Set R3} (hK : IsConvexBody K) (x : R3) :
    gauge (halvedDiff K) x = 0 ↔ x = 0 :=
  gauge_eq_zero_iff (halvedDiff_isConvexBody hK) (zero_mem_interior_halvedDiff hK) x

/-! ### Support function basic properties -/

lemma supportFn_bddAbove {C : Set R3} (hC : IsCompact C) (u : R3) :
    BddAbove ((fun x : R3 => inner ℝ x u) '' C) :=
  (hC.image (continuous_id.inner continuous_const)).bddAbove

/-- For a nonempty compact set `C`, the support function `supportFn C u` is attained on `C`. -/
theorem exists_mem_supportFn_eq {C : Set R3} (hC : IsCompact C) (hCne : C.Nonempty) (u : R3) :
    ∃ x ∈ C, inner ℝ x u = supportFn C u := by
  have hcont : Continuous (fun x : R3 => inner ℝ x u) := continuous_id.inner continuous_const
  obtain ⟨x, hxC, hxmax⟩ := hC.exists_isMaxOn hCne hcont.continuousOn
  refine ⟨x, hxC, le_antisymm ?_ ?_⟩
  · exact le_csSup (supportFn_bddAbove hC u) (mem_image_of_mem _ hxC)
  · refine csSup_le (hCne.image _) ?_
    rintro _ ⟨y, hyC, rfl⟩
    exact hxmax hyC

/-- Every point `x ∈ C` satisfies `⟨x, u⟩ ≤ supportFn C u`. -/
theorem inner_le_supportFn {C : Set R3} (hC : IsCompact C) {x : R3} (hx : x ∈ C) (u : R3) :
    inner ℝ x u ≤ supportFn C u :=
  le_csSup (supportFn_bddAbove hC u) (mem_image_of_mem _ hx)

/-- Characterization of upper bounds on `supportFn C u`. -/
theorem supportFn_le_iff {C : Set R3} (hC : IsCompact C) (hCne : C.Nonempty) (u : R3) (c : ℝ) :
    supportFn C u ≤ c ↔ ∀ x ∈ C, inner ℝ x u ≤ c := by
  constructor
  · intro h x hx
    exact (inner_le_supportFn hC hx u).trans h
  · intro h
    refine csSup_le (hCne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact h x hx

/-- Monotonicity of the support function with respect to set inclusion. -/
theorem supportFn_mono {C₁ C₂ : Set R3} (hC₁ne : C₁.Nonempty) (hC₂ : IsCompact C₂)
    (hsub : C₁ ⊆ C₂) (u : R3) :
    supportFn C₁ u ≤ supportFn C₂ u := by
  refine csSup_le (hC₁ne.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact inner_le_supportFn hC₂ (hsub hx) u

/-- Lipschitz continuity of the support function of a nonempty compact set. -/
theorem supportFn_continuous {C : Set R3} (hC : IsCompact C) (hCne : C.Nonempty) :
    Continuous (supportFn C) := by
  obtain ⟨R₀, hR₀⟩ := hC.isBounded.subset_closedBall (0 : R3)
  let R : ℝ := max R₀ 0
  have hR_nonneg : 0 ≤ R := le_max_right R₀ 0
  have hbound : ∀ x ∈ C, ‖x‖ ≤ R := by
    intro x hx
    have hle : ‖x‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hx
    exact hle.trans (le_max_left R₀ 0)
  let R_nn : ℝ≥0 := ⟨R, hR_nonneg⟩
  have hlip : LipschitzWith R_nn (supportFn C) := by
    refine LipschitzWith.of_dist_le_mul fun u v => ?_
    rw [Real.dist_eq, dist_eq_norm]
    change |supportFn C u - supportFn C v| ≤ R * ‖u - v‖
    have hstep : ∀ a b : R3, supportFn C a - supportFn C b ≤ R * ‖a - b‖ := by
      intro a b
      obtain ⟨x, hxC, hxa⟩ := exists_mem_supportFn_eq hC hCne a
      have hxb : inner ℝ x b ≤ supportFn C b := inner_le_supportFn hC hxC b
      have hdiff : inner ℝ x a - inner ℝ x b = inner ℝ x (a - b) := by rw [inner_sub_right]
      have hcs : inner ℝ x (a - b) ≤ ‖x‖ * ‖a - b‖ := real_inner_le_norm x (a - b)
      calc supportFn C a - supportFn C b
          ≤ inner ℝ x a - inner ℝ x b := by linarith
        _ = inner ℝ x (a - b) := hdiff
        _ ≤ ‖x‖ * ‖a - b‖ := hcs
        _ ≤ R * ‖a - b‖ := mul_le_mul_of_nonneg_right (hbound x hxC) (norm_nonneg _)
    rw [abs_le]
    refine ⟨?_, hstep u v⟩
    have := hstep v u
    rw [norm_sub_rev] at this
    linarith
  exact hlip.continuous

/-- Support function of the halved difference body `½(K - K)`. -/
theorem supportFn_halvedDiff {K : Set R3} (hK : IsCompact K) (hKne : K.Nonempty) (u : R3) :
    supportFn (halvedDiff K) u = (supportFn K u + supportFn K (-u)) / 2 := by
  have hS_compact : IsCompact (halvedDiff K) := by
    rw [halvedDiff_eq_image]
    exact (hK.prod hK).image
      (((continuous_const : Continuous fun _ : R3 × R3 => (1 / 2 : ℝ))).smul
        (continuous_fst.sub continuous_snd))
  have hSne : (halvedDiff K).Nonempty := by
    obtain ⟨x, hx⟩ := hKne
    exact ⟨0, x, hx, x, hx, by simp⟩
  apply le_antisymm
  · rw [supportFn_le_iff hS_compact hSne]
    rintro z ⟨x, hx, y, hy, rfl⟩
    rw [inner_smul_left]
    simp only [RCLike.conj_to_real]
    rw [inner_sub_left]
    have hx' : inner ℝ x u ≤ supportFn K u := inner_le_supportFn hK hx u
    have hy' : -inner ℝ y u ≤ supportFn K (-u) := by
      rw [← inner_neg_right]
      exact inner_le_supportFn hK hy (-u)
    linarith
  · obtain ⟨x, hx, hxu⟩ := exists_mem_supportFn_eq hK hKne u
    obtain ⟨y, hy, hyu⟩ := exists_mem_supportFn_eq hK hKne (-u)
    have hz : (1 / 2 : ℝ) • (x - y) ∈ halvedDiff K := ⟨x, hx, y, hy, rfl⟩
    have hle := inner_le_supportFn hS_compact hz u
    rw [inner_smul_left] at hle
    simp only [RCLike.conj_to_real] at hle
    rw [inner_sub_left] at hle
    have hyu' : inner ℝ y u = -supportFn K (-u) := by
      rw [← hyu, inner_neg_right, neg_neg]
    linarith

/-- Positive homogeneity of the support function. -/
theorem supportFn_smul_nonneg {C : Set R3} (hC : IsCompact C) (hCne : C.Nonempty)
    {α : ℝ} (hα : 0 ≤ α) (u : R3) :
    supportFn C (α • u) = α * supportFn C u := by
  apply le_antisymm
  · rw [supportFn_le_iff hC hCne]
    intro x hx
    rw [inner_smul_right]
    exact mul_le_mul_of_nonneg_left (inner_le_supportFn hC hx u) hα
  · obtain ⟨x, hx, hxu⟩ := exists_mem_supportFn_eq hC hCne u
    have hle := inner_le_supportFn hC hx (α • u)
    rw [inner_smul_right, hxu] at hle
    exact hle

/-- Subadditivity of the support function. -/
theorem supportFn_add_le {C : Set R3} (hC : IsCompact C) (hCne : C.Nonempty) (u v : R3) :
    supportFn C (u + v) ≤ supportFn C u + supportFn C v := by
  rw [supportFn_le_iff hC hCne]
  intro x hx
  rw [inner_add_right]
  exact add_le_add (inner_le_supportFn hC hx u) (inner_le_supportFn hC hx v)

/-- If `supportFn C₁ ≤ supportFn C₂` everywhere and `C₂` is compact and convex, then `C₁ ⊆ C₂`. -/
theorem subset_of_supportFn_le {C₁ C₂ : Set R3} (hC₁ : IsCompact C₁)
    (hC₂ : IsCompact C₂) (hC₂ne : C₂.Nonempty) (hC₂conv : Convex ℝ C₂)
    (hle : ∀ u : R3, supportFn C₁ u ≤ supportFn C₂ u) :
    C₁ ⊆ C₂ := by
  intro y₀ hy₀
  by_contra hnot
  obtain ⟨w, hw_ne, hsep⟩ :=
    exists_strict_separating_vector hC₂ne hC₂.isClosed hC₂conv hnot
  have h2 : supportFn C₂ w ≤ inner ℝ y₀ w - ‖w‖ ^ 2 := by
    rw [supportFn_le_iff hC₂ hC₂ne]
    intro q hq
    rw [real_inner_comm w q, real_inner_comm w y₀]
    exact hsep q hq
  have h1 : inner ℝ y₀ w ≤ supportFn C₁ w := inner_le_supportFn hC₁ hy₀ w
  have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
  linarith [hle w]

/-- Two nonempty compact convex sets with equal support functions are equal. -/
theorem eq_of_supportFn_eq {C₁ C₂ : Set R3}
    (hC₁ : IsCompact C₁) (hC₁ne : C₁.Nonempty) (hC₁conv : Convex ℝ C₁)
    (hC₂ : IsCompact C₂) (hC₂ne : C₂.Nonempty) (hC₂conv : Convex ℝ C₂)
    (heq : ∀ u : R3, supportFn C₁ u = supportFn C₂ u) :
    C₁ = C₂ :=
  subset_antisymm
    (subset_of_supportFn_le hC₁ hC₂ hC₂ne hC₂conv fun u => (heq u).le)
    (subset_of_supportFn_le hC₂ hC₁ hC₁ne hC₁conv fun u => (heq u).ge)

/-- At a boundary point `x₀` with outward unit normal `n`, `supportFn C n = ⟨x₀, n⟩`. -/
theorem supportFn_eq_of_supporting_normal {C : Set R3} (hC : IsCompact C) {x₀ n : R3}
    (hx₀ : x₀ ∈ C) (hsup : ∀ x ∈ C, inner ℝ n x ≤ inner ℝ n x₀) :
    supportFn C n = inner ℝ x₀ n := by
  apply le_antisymm
  · rw [supportFn_le_iff hC ⟨x₀, hx₀⟩]
    intro x hx
    rw [real_inner_comm n x, real_inner_comm n x₀]
    exact hsup x hx
  · exact inner_le_supportFn hC hx₀ n

end

end Hadwiger3D
