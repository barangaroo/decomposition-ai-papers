import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open Set Metric Filter MeasureTheory
open scoped Topology Pointwise ENNReal

namespace HadwigerHighDim

noncomputable section

/-- `n`-dimensional Euclidean space `ℝⁿ`. -/
abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A compact convex body in `ℝⁿ` with nonempty interior. -/
def IsConvexBody {n : ℕ} (K : Set (Rn n)) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

/-- Central symmetry (`K = -K`). -/
def IsSymm {n : ℕ} (K : Set (Rn n)) : Prop :=
  ∀ x ∈ K, -x ∈ K

/-- Illumination of a boundary point `x ∈ ∂K` by a nonzero direction `u`. -/
def Illuminates {n : ℕ} (K : Set (Rn n)) (u x : Rn n) : Prop :=
  u ≠ 0 ∧ ∃ t : ℝ, 0 < t ∧ x + t • u ∈ interior K

/-- Boundary illumination by `m` unit directions. -/
def UnitIlluminates {n : ℕ} (K : Set (Rn n)) (m : ℕ) : Prop :=
  ∃ (u : Fin m → Rn n), (∀ i, ‖u i‖ = 1) ∧
    ∀ x ∈ frontier K, ∃ i : Fin m, ∃ t : ℝ, 0 < t ∧ x + t • u i ∈ interior K

/-- Opposite-pair boundary illumination by `m` antipodal unit pairs (`2m` directions). -/
def OppositePairIlluminates {n : ℕ} (K : Set (Rn n)) (m : ℕ) : Prop :=
  ∃ (u : Fin m → Rn n), (∀ i, ‖u i‖ = 1) ∧
    ∀ x ∈ frontier K, ∃ i : Fin m, ∃ t : ℝ, 0 < t ∧
      (x + t • u i ∈ interior K ∨ x + t • (-u i) ∈ interior K)

/-- Covering of `K` by `m` smaller positive homothetic copies with uniform ratio `r ∈ (0, 1)`. -/
def CoveredByHomothets {n : ℕ} (K : Set (Rn n)) (m : ℕ) : Prop :=
  ∃ (r : ℝ), 0 < r ∧ r < 1 ∧
    ∃ (v : Fin m → Rn n), K ⊆ ⋃ i : Fin m, (fun x ↦ r • x + v i) '' K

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
lemma IsConvexBody.measurableSet {n : ℕ} {K : Set (Rn n)} (hK : IsConvexBody K) :
    MeasurableSet K := hK.isClosed.measurableSet

/-! ### Topological and convexity primitives -/

lemma convexBody_frontier_eq {n : ℕ} {K : Set (Rn n)} (hK : IsConvexBody K) :
    frontier K = K \ interior K := by
  rw [frontier, hK.isClosed.closure_eq]

lemma convex_interior_segment_of_mem {n : ℕ} {K : Set (Rn n)} (hK : Convex ℝ K)
    {p x : Rn n} (hp : p ∈ interior K) (hx : x ∈ K) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (1 - t) • x + t • p ∈ interior K := by
  by_cases ht1' : t = 1
  · subst ht1'; simpa using hp
  · have hmem : (1 - t) • x + t • p ∈
        (fun z : Rn n ↦ (1 - t) • x + t • z) '' interior K := ⟨p, hp, rfl⟩
    have hopen : IsOpen ((fun z : Rn n ↦ (1 - t) • x + t • z) '' interior K) := by
      let e : Rn n ≃ₜ Rn n :=
        (Homeomorph.smulOfNeZero t ht0.ne').trans (Homeomorph.addLeft ((1 - t) • x))
      exact e.isOpenMap _ isOpen_interior
    have hsub : (fun z : Rn n ↦ (1 - t) • x + t • z) '' interior K ⊆ K := by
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
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht0, ← dist_eq_norm,
        dist_comm]
      have htle : t ≤ ε / (2 * dist p x) := min_le_right _ _
      calc t * dist p x ≤ (ε / (2 * dist p x)) * dist p x :=
            mul_le_mul_of_nonneg_right htle hdist_pos.le
        _ = ε / 2 := by field_simp [hdist_pos.ne']
        _ < ε := half_lt_self hε

lemma neg_mem_interior_of_symm {n : ℕ} {K : Set (Rn n)} (hK_symm : IsSymm K)
    {x : Rn n} (hx : x ∈ interior K) : -x ∈ interior K := by
  have hmem : -x ∈ (Homeomorph.neg (Rn n)) '' interior K := ⟨x, hx, rfl⟩
  have hopen : IsOpen ((Homeomorph.neg (Rn n)) '' interior K) :=
    (Homeomorph.neg (Rn n)).isOpenMap _ isOpen_interior
  have hsub : (Homeomorph.neg (Rn n)) '' interior K ⊆ K := by
    rintro _ ⟨z, hz, rfl⟩
    exact hK_symm z (interior_subset hz)
  exact interior_maximal hsub hopen hmem

lemma zero_mem_interior_of_symm {n : ℕ} {K : Set (Rn n)} (hK : IsConvexBody K)
    (hK_symm : IsSymm K) : (0 : Rn n) ∈ interior K := by
  obtain ⟨p, hp⟩ := hK.interior_nonempty
  have hnp : -p ∈ interior K := neg_mem_interior_of_symm hK_symm hp
  have h0 : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • (-p) = 0 := by
    rw [← smul_add, add_neg_cancel, smul_zero]
  rw [← h0]
  exact hK.convex_interior hp hnp (by norm_num) (by norm_num) (by norm_num)

lemma neg_mem_frontier_of_symm {n : ℕ} {K : Set (Rn n)} (hK : IsConvexBody K)
    (hK_symm : IsSymm K) {x : Rn n} (hx : x ∈ frontier K) : -x ∈ frontier K := by
  rw [convexBody_frontier_eq hK] at hx ⊢
  refine ⟨hK_symm x hx.1, fun h => hx.2 ?_⟩
  simpa using neg_mem_interior_of_symm hK_symm h

/-- For `a ≥ 0`, `b > 0`, `x ∈ K`, `y ∈ interior K`: `a • x + b • y ∈ (a + b) • interior K`. -/
lemma smul_add_smul_mem_interior {n : ℕ} {K : Set (Rn n)} (hK : Convex ℝ K)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) {x y : Rn n} (hx : x ∈ K) (hy : y ∈ interior K) :
    a • x + b • y ∈ (fun z : Rn n ↦ (a + b) • z) '' interior K := by
  have hab : 0 < a + b := by linarith
  let t : ℝ := b / (a + b)
  have ht0 : 0 < t := div_pos hb hab
  have ht1 : t ≤ 1 := (div_le_one hab).mpr (by linarith)
  have h1t : 1 - t = a / (a + b) := by dsimp only [t]; field_simp [hab.ne']; ring
  have hmem : (1 - t) • x + t • y ∈ interior K :=
    convex_interior_segment_of_mem hK hy hx ht0 ht1
  refine ⟨(1 - t) • x + t • y, hmem, ?_⟩
  dsimp only
  rw [smul_add, smul_smul, smul_smul, h1t]
  dsimp only [t]
  have ha' : (a + b) * (a / (a + b)) = a := by field_simp [hab.ne']
  have hb' : (a + b) * (b / (a + b)) = b := by field_simp [hab.ne']
  rw [ha', hb']

/-- For `c > 0`, `interior (c • K) = c • interior K`. -/
lemma interior_smul_image {n : ℕ} {K : Set (Rn n)} {c : ℝ} (hc : 0 < c) :
    interior ((fun x : Rn n ↦ c • x) '' K) = (fun x : Rn n ↦ c • x) '' interior K := by
  let e : Rn n ≃ₜ Rn n := Homeomorph.smulOfNeZero c hc.ne'
  exact (e.image_interior K).symm

/-- For `c > 0`, `frontier (c • K) = c • frontier K`. -/
lemma frontier_smul_image {n : ℕ} {K : Set (Rn n)} {c : ℝ} (hc : 0 < c) :
    frontier ((fun x : Rn n ↦ c • x) '' K) = (fun x : Rn n ↦ c • x) '' frontier K := by
  let e : Rn n ≃ₜ Rn n := Homeomorph.smulOfNeZero c hc.ne'
  exact (e.image_frontier K).symm

lemma isConvexBody_smul {n : ℕ} {K : Set (Rn n)} (hK : IsConvexBody K) {c : ℝ} (hc : 0 < c) :
    IsConvexBody ((fun x : Rn n ↦ c • x) '' K) := by
  let e : Rn n ≃ₜ Rn n := Homeomorph.smulOfNeZero c hc.ne'
  refine ⟨hK.isCompact.image e.continuous, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    refine ⟨a • x + b • y, hK.convex hx hy ha hb hab, ?_⟩
    dsimp only
    rw [smul_add, smul_comm c a x, smul_comm c b y]
  · rw [interior_smul_image hc]
    exact hK.interior_nonempty.image _

lemma isSymm_smul {n : ℕ} {K : Set (Rn n)} (hK_symm : IsSymm K) (c : ℝ) :
    IsSymm ((fun x : Rn n ↦ c • x) '' K) := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨-x, hK_symm x hx, ?_⟩
  dsimp only
  rw [smul_neg]

lemma isConvexBody_translate {n : ℕ} {K : Set (Rn n)} (hK : IsConvexBody K) (b : Rn n) :
    IsConvexBody ((fun x : Rn n ↦ x + b) '' K) := by
  let e : Rn n ≃ₜ Rn n := Homeomorph.addRight b
  refine ⟨hK.isCompact.image e.continuous, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b' ha hb' hab
    refine ⟨a • x + b' • y, hK.convex hx hy ha hb' hab, ?_⟩
    dsimp only
    have hb_eq : a • b + b' • b = b := by rw [← add_smul, hab, one_smul]
    calc a • x + b' • y + b = a • x + b' • y + (a • b + b' • b) := by rw [hb_eq]
      _ = a • (x + b) + b' • (y + b) := by rw [smul_add, smul_add]; abel
  · have hint : interior ((fun x : Rn n ↦ x + b) '' K) = (fun x : Rn n ↦ x + b) '' interior K :=
      (e.image_interior K).symm
    rw [hint]
    exact hK.interior_nonempty.image _

/-! ### Minkowski gauge properties for convex bodies containing `0 ∈ int(K)` -/

lemma gauge_lt_one_iff {n : ℕ} {K : Set (Rn n)} (hK : IsConvexBody K)
    (h0 : (0 : Rn n) ∈ interior K) (x : Rn n) :
    gauge K x < 1 ↔ x ∈ interior K :=
  gauge_lt_one_iff_mem_interior hK.convex (mem_interior_iff_mem_nhds.mp h0)

lemma gauge_le_one_iff {n : ℕ} {K : Set (Rn n)} (hK : IsConvexBody K)
    (h0 : (0 : Rn n) ∈ interior K) (x : Rn n) :
    gauge K x ≤ 1 ↔ x ∈ K := by
  rw [gauge_le_one_iff_mem_closure hK.convex (mem_interior_iff_mem_nhds.mp h0),
    hK.isClosed.closure_eq]

lemma gauge_eq_one_iff {n : ℕ} {K : Set (Rn n)} (hK : IsConvexBody K)
    (h0 : (0 : Rn n) ∈ interior K) (x : Rn n) :
    gauge K x = 1 ↔ x ∈ frontier K := by
  rw [convexBody_frontier_eq hK, Set.mem_sdiff, ← gauge_le_one_iff hK h0, ← gauge_lt_one_iff hK h0]
  constructor
  · intro h; exact ⟨h.le, not_lt.mpr h.ge⟩
  · rintro ⟨hle, hnotlt⟩; exact le_antisymm hle (not_lt.mp hnotlt)

lemma gauge_add_le_of_body {n : ℕ} {K : Set (Rn n)} (hK : IsConvexBody K)
    (h0 : (0 : Rn n) ∈ interior K) (x y : Rn n) :
    gauge K (x + y) ≤ gauge K x + gauge K y :=
  gauge_add_le hK.convex (absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp h0)) x y

lemma gauge_neg_of_symm {n : ℕ} {K : Set (Rn n)} (hK_symm : IsSymm K) (x : Rn n) :
    gauge K (-x) = gauge K x := by
  unfold gauge
  congr 1
  ext r
  simp only [mem_ofPred_eq, and_congr_right_iff]
  intro _
  constructor
  · rintro ⟨k, hk, hkx⟩
    refine ⟨-k, hK_symm k hk, ?_⟩
    dsimp only at hkx ⊢
    rw [smul_neg, hkx, neg_neg]
  · rintro ⟨k, hk, hkx⟩
    refine ⟨-k, hK_symm k hk, ?_⟩
    dsimp only at hkx ⊢
    rw [smul_neg, hkx]

lemma gauge_eq_zero_iff_zero {n : ℕ} {K : Set (Rn n)} (hK : IsConvexBody K)
    (h0 : (0 : Rn n) ∈ interior K) (x : Rn n) :
    gauge K x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    obtain ⟨R, hR⟩ := hK.isCompact.isBounded.subset_closedBall (0 : Rn n)
    by_contra hne
    have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hne
    have hR0 : 0 ≤ R := by
      have h0K : (0 : Rn n) ∈ K := interior_subset h0
      have := hR h0K
      simpa using this
    let t : ℝ := (R + 1) / ‖x‖
    have ht0 : 0 < t := div_pos (by linarith) hxn
    have hgt : gauge K (t • x) = 0 := by
      rw [gauge_smul_of_nonneg ht0.le, hx, smul_eq_mul, mul_zero]
    have hmem : t • x ∈ K := (gauge_le_one_iff hK h0 _).mp (by linarith)
    have hle : ‖t • x‖ ≤ R := by
      have := hR hmem
      simpa [Metric.mem_closedBall, dist_zero_right] using this
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0] at hle
    have : t * ‖x‖ = R + 1 := by dsimp only [t]; field_simp [hxn.ne']
    linarith
  · rintro rfl
    exact gauge_zero

lemma gauge_pos_of_ne_zero {n : ℕ} {K : Set (Rn n)} (hK : IsConvexBody K)
    (h0 : (0 : Rn n) ∈ interior K) {x : Rn n} (hx : x ≠ 0) :
    0 < gauge K x :=
  lt_of_le_of_ne (gauge_nonneg x) (Ne.symm (mt (gauge_eq_zero_iff_zero hK h0 x).mp hx))

lemma gauge_continuous {n : ℕ} {K : Set (Rn n)} (hK : IsConvexBody K)
    (h0 : (0 : Rn n) ∈ interior K) : Continuous (gauge K) :=
  continuous_gauge hK.convex (mem_interior_iff_mem_nhds.mp h0)

lemma mem_smul_iff_gauge_le {n : ℕ} {K : Set (Rn n)} (hK : IsConvexBody K)
    (h0 : (0 : Rn n) ∈ interior K) {r : ℝ} (hr : 0 < r) (x : Rn n) :
    x ∈ (fun z : Rn n ↦ r • z) '' K ↔ gauge K x ≤ r := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [gauge_smul_of_nonneg hr.le, smul_eq_mul]
    have hk1 : gauge K k ≤ 1 := (gauge_le_one_iff hK h0 k).mpr hk
    nlinarith
  · intro hle
    refine ⟨r⁻¹ • x, ?_, smul_inv_smul₀ hr.ne' x⟩
    rw [← gauge_le_one_iff hK h0, gauge_smul_of_nonneg (inv_nonneg.mpr hr.le), smul_eq_mul]
    calc r⁻¹ * gauge K x ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hr.le)
      _ = 1 := inv_mul_cancel₀ hr.ne'

lemma mem_smul_interior_iff_gauge_lt {n : ℕ} {K : Set (Rn n)} (hK : IsConvexBody K)
    (h0 : (0 : Rn n) ∈ interior K) {r : ℝ} (hr : 0 < r) (x : Rn n) :
    x ∈ (fun z : Rn n ↦ r • z) '' interior K ↔ gauge K x < r := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [gauge_smul_of_nonneg hr.le, smul_eq_mul]
    have hk1 : gauge K k < 1 := (gauge_lt_one_iff hK h0 k).mpr hk
    nlinarith
  · intro hlt
    refine ⟨r⁻¹ • x, ?_, smul_inv_smul₀ hr.ne' x⟩
    rw [← gauge_lt_one_iff hK h0, gauge_smul_of_nonneg (inv_nonneg.mpr hr.le), smul_eq_mul]
    calc r⁻¹ * gauge K x < r⁻¹ * r := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hr)
      _ = 1 := inv_mul_cancel₀ hr.ne'

lemma gauge_sub_le_of_symm {n : ℕ} {K : Set (Rn n)} (hK : IsConvexBody K)
    (hK_symm : IsSymm K) (x y : Rn n) :
    |gauge K x - gauge K y| ≤ gauge K (x - y) := by
  have h0 := zero_mem_interior_of_symm hK hK_symm
  rw [abs_le]
  constructor
  · have h1 : gauge K y ≤ gauge K x + gauge K (y - x) := by
      simpa [add_sub_cancel] using gauge_add_le_of_body hK h0 x (y - x)
    have hsym : gauge K (y - x) = gauge K (x - y) := by
      rw [← neg_sub x y, gauge_neg_of_symm hK_symm]
    linarith
  · have h1 : gauge K x ≤ gauge K y + gauge K (x - y) := by
      simpa [add_sub_cancel] using gauge_add_le_of_body hK h0 y (x - y)
    linarith

/-! ### Lebesgue volume properties on `ℝⁿ` -/

lemma volume_smul_image {n : ℕ} (c : ℝ) (s : Set (Rn n)) :
    volume ((fun x : Rn n ↦ c • x) '' s) = ENNReal.ofReal (|c| ^ n) * volume s := by
  change volume (c • s) = _
  rw [Measure.addHaar_smul, finrank_euclideanSpace_fin]
  simp [ENNReal.ofReal_pow (abs_nonneg c)]

lemma volume_smul_image_of_nonneg {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (s : Set (Rn n)) :
    volume ((fun x : Rn n ↦ c • x) '' s) = ENNReal.ofReal (c ^ n) * volume s := by
  rw [volume_smul_image, abs_of_nonneg hc]

lemma volume_translate_image {n : ℕ} (b : Rn n) (s : Set (Rn n)) :
    volume ((fun x : Rn n ↦ x + b) '' s) = volume s := by
  have heq : (fun x : Rn n ↦ x + b) '' s = (fun x : Rn n ↦ x + -b) ⁻¹' s := by
    ext z
    simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · intro hz; exact ⟨z + -b, hz, by abel⟩
  rw [heq]
  exact measure_preimage_add_right volume (-b) s

lemma volume_neg_image {n : ℕ} (s : Set (Rn n)) :
    volume ((fun x : Rn n ↦ -x) '' s) = volume s := by
  have heq : (fun x : Rn n ↦ -x) '' s = (fun x : Rn n ↦ (-1 : ℝ) • x) '' s := by
    ext z; simp
  rw [heq, volume_smul_image]
  simp

lemma volume_convexBody_pos {n : ℕ} {K : Set (Rn n)} (hK : IsConvexBody K) :
    0 < volume K := by
  obtain ⟨p, hp⟩ := hK.interior_nonempty
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  exact lt_of_lt_of_le (Metric.measure_ball_pos volume p hr) (measure_mono hball)

lemma volume_convexBody_ne_top {n : ℕ} {K : Set (Rn n)} (hK : IsConvexBody K) :
    volume K ≠ ⊤ :=
  hK.isCompact.measure_lt_top.ne

lemma volume_frontier_eq_zero {n : ℕ} {K : Set (Rn n)} (hK : IsConvexBody K) :
    volume (frontier K) = 0 := by
  obtain ⟨p₀, hp₀⟩ := hK.interior_nonempty
  let K₀ : Set (Rn n) := (fun x ↦ x + -p₀) '' K
  have hK₀ : IsConvexBody K₀ := isConvexBody_translate hK (-p₀)
  have h0 : (0 : Rn n) ∈ interior K₀ := by
    let e : Rn n ≃ₜ Rn n := Homeomorph.addRight (-p₀)
    have hint : interior K₀ = e '' interior K := (e.image_interior K).symm
    rw [hint]
    exact ⟨p₀, hp₀, by simp [e]⟩
  have hvol_eq : volume (interior K₀) = volume K₀ := by
    apply le_antisymm (measure_mono interior_subset)
    have hle_seq : ∀ k : ℕ,
        ENNReal.ofReal ((1 - 1 / ((k : ℝ) + 2)) ^ n) * volume K₀ ≤ volume (interior K₀) := by
      intro k
      let c : ℝ := 1 - 1 / ((k : ℝ) + 2)
      have hc0 : 0 < c := by
        dsimp only [c]
        have : (1 : ℝ) / ((k : ℝ) + 2) < 1 := by
          rw [div_lt_one (by positivity)]; linarith
        linarith
      have hc1 : c < 1 := by
        dsimp only [c]
        have : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
        linarith
      have hsub : (fun x : Rn n ↦ c • x) '' K₀ ⊆ interior K₀ := by
        rintro _ ⟨x, hx, rfl⟩
        rw [← gauge_lt_one_iff hK₀ h0, gauge_smul_of_nonneg hc0.le, smul_eq_mul]
        have hx1 : gauge K₀ x ≤ 1 := (gauge_le_one_iff hK₀ h0 x).mpr hx
        nlinarith
      calc ENNReal.ofReal (c ^ n) * volume K₀
          = volume ((fun x : Rn n ↦ c • x) '' K₀) := (volume_smul_image_of_nonneg hc0.le K₀).symm
        _ ≤ volume (interior K₀) := measure_mono hsub
    have htend : Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((1 - 1 / ((k : ℝ) + 2)) ^ n) * volume K₀)
        atTop (𝓝 (ENNReal.ofReal ((1 - 0 : ℝ) ^ n) * volume K₀)) := by
      have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
        have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        have hcomp : (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) =
            (fun k : ℕ ↦ (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1)) := by
          ext k; push_cast; ring
        rw [hcomp]
        exact h.comp (tendsto_add_atTop_nat 1)
      have h2 : Tendsto (fun k : ℕ ↦ (1 - 1 / ((k : ℝ) + 2)) ^ n) atTop (𝓝 ((1 - 0 : ℝ) ^ n)) :=
        (tendsto_const_nhds.sub h1).pow n
      have h3 := (ENNReal.continuous_ofReal.tendsto _).comp h2
      exact ENNReal.Tendsto.mul_const h3 (Or.inr (volume_convexBody_ne_top hK₀))
    have hlim : ENNReal.ofReal ((1 - 0 : ℝ) ^ n) * volume K₀ = volume K₀ := by simp
    rw [hlim] at htend
    exact le_of_tendsto' htend hle_seq
  have hfr0 : volume (frontier K₀) = 0 := by
    rw [convexBody_frontier_eq hK₀]
    rw [measure_sdiff interior_subset isOpen_interior.nullMeasurableSet
      (ne_top_of_le_ne_top (volume_convexBody_ne_top hK₀) (measure_mono interior_subset)),
      hvol_eq, tsub_self]
  have hfr_img : frontier K₀ = (fun x : Rn n ↦ x + -p₀) '' frontier K := by
    let e : Rn n ≃ₜ Rn n := Homeomorph.addRight (-p₀)
    exact (e.image_frontier K).symm
  rw [hfr_img, volume_translate_image] at hfr0
  exact hfr0

lemma volume_interior_eq {n : ℕ} {K : Set (Rn n)} (hK : IsConvexBody K) :
    volume (interior K) = volume K := by
  have hfr := volume_frontier_eq_zero hK
  rw [convexBody_frontier_eq hK] at hfr
  have hadd := measure_inter_add_sdiff (μ := volume) K (t := interior K) isOpen_interior.measurableSet
  rw [inter_eq_right.mpr interior_subset, hfr, add_zero] at hadd
  exact hadd

lemma exists_scale_volume_eq_one {n : ℕ} (hn : 1 ≤ n) {K : Set (Rn n)} (hK : IsConvexBody K) :
    ∃ c : ℝ, 0 < c ∧ volume ((fun x : Rn n ↦ c • x) '' K) = 1 := by
  have hpos : 0 < (volume K).toReal :=
    ENNReal.toReal_pos (volume_convexBody_pos hK).ne' (volume_convexBody_ne_top hK)
  let c : ℝ := ((volume K).toReal) ^ (-(1 : ℝ) / (n : ℝ))
  have hc : 0 < c := Real.rpow_pos_of_pos hpos _
  refine ⟨c, hc, ?_⟩
  rw [volume_smul_image_of_nonneg hc.le]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hcn : c ^ n = ((volume K).toReal)⁻¹ := by
    dsimp only [c]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
    have hexp : (-(1 : ℝ) / (n : ℝ)) * (n : ℝ) = -1 := by field_simp [hn_pos.ne']
    rw [hexp, Real.rpow_neg_one]
  rw [hcn]
  have hvol : volume K = ENNReal.ofReal (volume K).toReal :=
    (ENNReal.ofReal_toReal (volume_convexBody_ne_top hK)).symm
  calc ENNReal.ofReal (volume K).toReal⁻¹ * volume K
      = ENNReal.ofReal (volume K).toReal⁻¹ * ENNReal.ofReal (volume K).toReal := by rw [← hvol]
    _ = ENNReal.ofReal ((volume K).toReal⁻¹ * (volume K).toReal) :=
        (ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le)).symm
    _ = 1 := by rw [inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one]

/-! ### Illumination, Opposite-Pair Illumination, and Boltyanski Covering Bridge -/

lemma illuminates_of_sub_mem_interior {n : ℕ} {K : Set (Rn n)} (hK : IsConvexBody K)
    {x z : Rn n} (hx : x ∈ K) (hz : z ≠ 0) (hxz : x - z ∈ interior K) :
    Illuminates K (-z) x := by
  refine ⟨neg_ne_zero.mpr hz, 1 / 2, by norm_num, ?_⟩
  have heq : x + (1 / 2 : ℝ) • (-z) = (1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • (x - z) := by
    rw [smul_sub, sub_smul, one_smul, smul_neg]
    abel
  rw [heq]
  exact convex_interior_segment_of_mem hK.convex hxz hx (by norm_num) (by norm_num)

lemma unit_illuminates_of_nonzero {n : ℕ} {K : Set (Rn n)} {m : ℕ}
    {u : Fin m → Rn n} (h0 : ∀ i, u i ≠ 0)
    (hill : ∀ x ∈ frontier K, ∃ i : Fin m, ∃ t : ℝ, 0 < t ∧ x + t • u i ∈ interior K) :
    UnitIlluminates K m := by
  refine ⟨fun i ↦ ‖u i‖⁻¹ • u i, fun i ↦ ?_, fun x hx ↦ ?_⟩
  · have hpos : 0 < ‖u i‖ := norm_pos_iff.mpr (h0 i)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
  · obtain ⟨i, t, ht, hxt⟩ := hill x hx
    have hpos : 0 < ‖u i‖ := norm_pos_iff.mpr (h0 i)
    refine ⟨i, t * ‖u i‖, mul_pos ht hpos, ?_⟩
    rwa [mul_smul, smul_inv_smul₀ hpos.ne']

lemma opposite_pair_illuminates_of_nonzero {n : ℕ} {K : Set (Rn n)} {m : ℕ}
    {u : Fin m → Rn n} (h0 : ∀ i, u i ≠ 0)
    (hill : ∀ x ∈ frontier K, ∃ i : Fin m, ∃ t : ℝ, 0 < t ∧
      (x + t • u i ∈ interior K ∨ x + t • (-u i) ∈ interior K)) :
    OppositePairIlluminates K m := by
  refine ⟨fun i ↦ ‖u i‖⁻¹ • u i, fun i ↦ ?_, fun x hx ↦ ?_⟩
  · have hpos : 0 < ‖u i‖ := norm_pos_iff.mpr (h0 i)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
  · obtain ⟨i, t, ht, hxt⟩ := hill x hx
    have hpos : 0 < ‖u i‖ := norm_pos_iff.mpr (h0 i)
    refine ⟨i, t * ‖u i‖, mul_pos ht hpos, ?_⟩
    rcases hxt with h | h
    · left; rwa [mul_smul, smul_inv_smul₀ hpos.ne']
    · right
      have heq : (t * ‖u i‖) • -(‖u i‖⁻¹ • u i) = t • (-u i) := by
        rw [smul_neg, mul_smul, smul_inv_smul₀ hpos.ne', smul_neg]
      rwa [heq]

lemma unitIlluminates_mono {n : ℕ} {K : Set (Rn n)} {m₁ m₂ : ℕ} (h1 : 0 < m₁) (hle : m₁ ≤ m₂)
    (h : UnitIlluminates K m₁) : UnitIlluminates K m₂ := by
  obtain ⟨u, hu1, hill⟩ := h
  let f : Fin m₂ → Fin m₁ := fun i ↦ if hi : i.val < m₁ then ⟨i.val, hi⟩ else ⟨0, h1⟩
  refine ⟨fun i ↦ u (f i), fun i ↦ hu1 (f i), fun x hx ↦ ?_⟩
  obtain ⟨i, t, ht, hxt⟩ := hill x hx
  refine ⟨⟨i.val, lt_of_lt_of_le i.isLt hle⟩, t, ht, ?_⟩
  have hfi : f ⟨i.val, lt_of_lt_of_le i.isLt hle⟩ = i := by
    simp [f, i.isLt]
  dsimp only
  rwa [hfi]

lemma oppositePairIlluminates_mono {n : ℕ} {K : Set (Rn n)} {m₁ m₂ : ℕ} (h1 : 0 < m₁)
    (hle : m₁ ≤ m₂) (h : OppositePairIlluminates K m₁) : OppositePairIlluminates K m₂ := by
  obtain ⟨u, hu1, hill⟩ := h
  let f : Fin m₂ → Fin m₁ := fun i ↦ if hi : i.val < m₁ then ⟨i.val, hi⟩ else ⟨0, h1⟩
  refine ⟨fun i ↦ u (f i), fun i ↦ hu1 (f i), fun x hx ↦ ?_⟩
  obtain ⟨i, t, ht, hxt⟩ := hill x hx
  refine ⟨⟨i.val, lt_of_lt_of_le i.isLt hle⟩, t, ht, ?_⟩
  have hfi : f ⟨i.val, lt_of_lt_of_le i.isLt hle⟩ = i := by
    simp [f, i.isLt]
  dsimp only
  rwa [hfi]

lemma unitIlluminates_of_oppositePair {n : ℕ} {K : Set (Rn n)} {m : ℕ}
    (h : OppositePairIlluminates K m) : UnitIlluminates K (2 * m) := by
  obtain ⟨u, hu1, hill⟩ := h
  let d : Fin (2 * m) → Rn n := fun i ↦
    if hi : i.val < m then u ⟨i.val, hi⟩ else -u ⟨i.val - m, by omega⟩
  refine ⟨d, fun i ↦ ?_, fun x hx ↦ ?_⟩
  · dsimp only [d]
    split_ifs with hi
    · exact hu1 _
    · rw [norm_neg]; exact hu1 _
  · obtain ⟨i, t, ht, hxt⟩ := hill x hx
    rcases hxt with hpos | hneg
    · refine ⟨⟨i.val, by omega⟩, t, ht, ?_⟩
      simpa [d, i.isLt] using hpos
    · refine ⟨⟨i.val + m, by omega⟩, t, ht, ?_⟩
      have hnot : ¬ (i.val + m < m) := by omega
      have hsub : i.val + m - m = i.val := by omega
      have hdeq : d ⟨i.val + m, by omega⟩ = -u i := by
        simp [d, hnot]
      rwa [hdeq]

private lemma continuous_finset_inf' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.inf' hs (fun i ↦ f i x)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    have hcont_a : Continuous (f a) := hf a (Finset.mem_cons_self a s)
    have hcont_s : Continuous (fun x ↦ s.inf' hs (fun i ↦ f i x)) :=
      ih fun i hi ↦ hf i (Finset.mem_cons.mpr (Or.inr hi))
    have heq : (fun x ↦ (s.cons a ha).inf' (Finset.cons_nonempty ha) (fun i ↦ f i x)) =
        fun x ↦ min (f a x) (s.inf' hs (fun i ↦ f i x)) := by
      ext x; rw [Finset.inf'_cons]
    rw [heq]
    exact hcont_a.min hcont_s

/-- **Boltyanski's Theorem (`ℝⁿ`)**: Boundary illumination by `m > 0` directions implies covering
by `m` uniform smaller positive homothetic copies of `K`. -/
theorem coveredByHomothets_of_unitIlluminates {n : ℕ} {K : Set (Rn n)} (hK : IsConvexBody K)
    {m : ℕ} (hm : 0 < m) (hillum : UnitIlluminates K m) :
    CoveredByHomothets K m := by
  obtain ⟨u, _, hill⟩ := hillum
  let W : ℕ → Set (Rn n) := fun k ↦
    ⋃ i : Fin m, (fun x : Rn n ↦ x + ((1 : ℝ) / ((k : ℝ) + 1)) • u i) ⁻¹' interior K
  have hW_open : ∀ k : ℕ, IsOpen (W k) := fun k ↦
    isOpen_iUnion fun i ↦ isOpen_interior.preimage (continuous_id.add continuous_const)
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
      obtain ⟨i, t, ht, hxt⟩ := hill x hxfr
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
  let w : Fin m → Rn n := fun i ↦ -(((1 : ℝ) / ((N : ℝ) + 1)) • u i)
  have hcov : K ⊆ ⋃ i : Fin m, (fun x ↦ x + w i) '' interior K := by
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
  obtain ⟨p₀, hp₀⟩ := hK.interior_nonempty
  let T : Rn n ≃ₜ Rn n := Homeomorph.addRight (-p₀)
  let K₀ : Set (Rn n) := T '' K
  have hK₀ : IsConvexBody K₀ := isConvexBody_translate hK (-p₀)
  have hK₀_int : interior K₀ = T '' interior K := (T.image_interior K).symm
  have h0_int : (0 : Rn n) ∈ interior K₀ := by
    rw [hK₀_int]; exact ⟨p₀, hp₀, by simp [T]⟩
  have hne_fin : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let f : Rn n → ℝ := fun y ↦
    (Finset.univ : Finset (Fin m)).inf' hne_fin (fun i ↦ gauge K₀ (y - w i))
  have hf_cont : Continuous f := by
    refine continuous_finset_inf' Finset.univ hne_fin _ fun i _ ↦ ?_
    exact (gauge_continuous hK₀ h0_int).comp (continuous_id.sub continuous_const)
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
    have hlt : gauge K₀ (T x - w i) < 1 := (gauge_lt_one_iff hK₀ h0_int _).mpr hmem
    exact lt_of_le_of_lt (Finset.inf'_le (f := fun j ↦ gauge K₀ (T x - w j)) (Finset.mem_univ i)) hlt
  obtain ⟨y_max, hy_max_mem, hy_max⟩ :=
    hK₀.isCompact.exists_isMaxOn hK₀.nonempty hf_cont.continuousOn
  let r : ℝ := max (1 / 2) (f y_max)
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hr1 : r < 1 := max_lt (by norm_num) (hf_lt_one y_max hy_max_mem)
  refine ⟨r, hr0, hr1, fun i ↦ w i + (1 - r) • p₀, ?_⟩
  intro x hxK
  have hyK₀ : T x ∈ K₀ := mem_image_of_mem T hxK
  have hfle : f (T x) ≤ r := (hy_max hyK₀).trans (le_max_right _ _)
  obtain ⟨i, _, hi_eq⟩ := Finset.exists_mem_eq_inf' hne_fin (fun j ↦ gauge K₀ (T x - w j))
  have hgi : gauge K₀ (T x - w i) ≤ r := by
    change f (T x) = gauge K₀ (T x - w i) at hi_eq; linarith
  have hscaled : r⁻¹ • (T x - w i) ∈ K₀ := by
    rw [← gauge_le_one_iff hK₀ h0_int, gauge_smul_of_nonneg (inv_nonneg.mpr hr0.le)]
    calc r⁻¹ * gauge K₀ (T x - w i) ≤ r⁻¹ * r :=
          mul_le_mul_of_nonneg_left hgi (inv_nonneg.mpr hr0.le)
      _ = 1 := inv_mul_cancel₀ hr0.ne'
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

lemma oppositePairIlluminates_of_smul {n : ℕ} {K : Set (Rn n)} {c : ℝ} (hc : 0 < c) {m : ℕ}
    (h : OppositePairIlluminates ((fun x : Rn n ↦ c • x) '' K) m) :
    OppositePairIlluminates K m := by
  obtain ⟨u, hu1, hill⟩ := h
  refine ⟨u, hu1, fun x hx ↦ ?_⟩
  have hcx : c • x ∈ frontier ((fun z : Rn n ↦ c • z) '' K) := by
    rw [frontier_smul_image hc]; exact ⟨x, hx, rfl⟩
  obtain ⟨i, t, ht, hxt⟩ := hill (c • x) hcx
  refine ⟨i, t / c, div_pos ht hc, ?_⟩
  rw [interior_smul_image hc] at hxt
  rcases hxt with ⟨z, hz, hzeq⟩ | ⟨z, hz, hzeq⟩
  · left
    have hzx : z = x + (t / c) • u i := by
      apply smul_right_injective (Rn n) hc.ne'
      dsimp only at hzeq ⊢
      rw [smul_add, smul_smul, mul_div_cancel₀ _ hc.ne']
      exact hzeq
    rwa [← hzx]
  · right
    have hzx : z = x + (t / c) • (-u i) := by
      apply smul_right_injective (Rn n) hc.ne'
      dsimp only at hzeq ⊢
      rw [smul_add, smul_smul, mul_div_cancel₀ _ hc.ne']
      exact hzeq
    rwa [← hzx]

lemma unitIlluminates_of_smul {n : ℕ} {K : Set (Rn n)} {c : ℝ} (hc : 0 < c) {m : ℕ}
    (h : UnitIlluminates ((fun x : Rn n ↦ c • x) '' K) m) :
    UnitIlluminates K m := by
  obtain ⟨u, hu1, hill⟩ := h
  refine ⟨u, hu1, fun x hx ↦ ?_⟩
  have hcx : c • x ∈ frontier ((fun z : Rn n ↦ c • z) '' K) := by
    rw [frontier_smul_image hc]; exact ⟨x, hx, rfl⟩
  obtain ⟨i, t, ht, hxt⟩ := hill (c • x) hcx
  refine ⟨i, t / c, div_pos ht hc, ?_⟩
  rw [interior_smul_image hc] at hxt
  obtain ⟨z, hz, hzeq⟩ := hxt
  have hzx : z = x + (t / c) • u i := by
    apply smul_right_injective (Rn n) hc.ne'
    dsimp only at hzeq ⊢
    rw [smul_add, smul_smul, mul_div_cancel₀ _ hc.ne']
    exact hzeq
  rwa [← hzx]

lemma unitIlluminates_of_translate {n : ℕ} {K : Set (Rn n)} (b : Rn n) {m : ℕ}
    (h : UnitIlluminates ((fun x : Rn n ↦ x + b) '' K) m) :
    UnitIlluminates K m := by
  obtain ⟨u, hu1, hill⟩ := h
  let e : Rn n ≃ₜ Rn n := Homeomorph.addRight b
  have hfr : frontier ((fun z : Rn n ↦ z + b) '' K) = e '' frontier K := (e.image_frontier K).symm
  have hint : interior ((fun z : Rn n ↦ z + b) '' K) = e '' interior K := (e.image_interior K).symm
  refine ⟨u, hu1, fun x hx ↦ ?_⟩
  have hxb : x + b ∈ frontier ((fun z : Rn n ↦ z + b) '' K) := by
    rw [hfr]; exact ⟨x, hx, rfl⟩
  obtain ⟨i, t, ht, hxt⟩ := hill (x + b) hxb
  refine ⟨i, t, ht, ?_⟩
  rw [hint] at hxt
  obtain ⟨z, hz, hzeq⟩ := hxt
  have hzx : z = x + t • u i := by
    have h1 : z + b = (x + t • u i) + b := by
      change z + b = x + b + t • u i at hzeq
      calc z + b = x + b + t • u i := hzeq
        _ = (x + t • u i) + b := by abel
    exact add_right_cancel h1
  rwa [← hzx]

/-- Given a predicate `P` on `Finset α` with `P ∅` and a uniform cardinality bound `N`,
there exists a `Finset α` satisfying `P` of maximum cardinality. -/
lemma exists_max_card_finset {α : Type*} (P : Finset α → Prop) (h0 : P ∅)
    (N : ℕ) (hbound : ∀ X : Finset α, P X → X.card ≤ N) :
    ∃ X : Finset α, P X ∧ ∀ Y : Finset α, P Y → Y.card ≤ X.card := by
  let S : Set ℕ := {k | ∃ X : Finset α, P X ∧ X.card = k}
  have hSne : S.Nonempty := ⟨0, ∅, h0, rfl⟩
  have hSbdd : BddAbove S := ⟨N, fun k ⟨X, hPX, hXc⟩ ↦ hXc ▸ hbound X hPX⟩
  have hmem : sSup S ∈ S := Nat.sSup_mem hSne hSbdd
  obtain ⟨X, hPX, hXc⟩ := hmem
  refine ⟨X, hPX, fun Y hPY ↦ ?_⟩
  rw [hXc]
  exact le_csSup hSbdd ⟨Y, hPY, rfl⟩

/-- Any centrally symmetric finite set avoiding `0` has even cardinality and can be indexed
as `m` antipodal pairs (`2 * m = X.card`). -/
lemma symm_finset_even_and_pairs {n : ℕ} (X : Finset (Rn n))
    (hX_symm : ∀ x ∈ X, -x ∈ X) (h0 : (0 : Rn n) ∉ X) :
    ∃ (m : ℕ) (u : Fin m → Rn n),
      2 * m = X.card ∧ (∀ i, u i ∈ X) ∧
      ∀ x ∈ X, ∃ i : Fin m, x = u i ∨ x = -u i := by
  classical
  have hstrong : ∀ k : ℕ, ∀ Y : Finset (Rn n), Y.card = k →
      (∀ x ∈ Y, -x ∈ Y) → (0 : Rn n) ∉ Y →
      ∃ (m : ℕ) (u : Fin m → Rn n),
        2 * m = Y.card ∧ (∀ i, u i ∈ Y) ∧
        ∀ x ∈ Y, ∃ i : Fin m, x = u i ∨ x = -u i := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro Y hYc hYs hY0
      by_cases hYe : Y = ∅
      · subst hYe
        exact ⟨0, Fin.elim0, by simp, fun i ↦ i.elim0, fun x hx ↦ by simp at hx⟩
      · obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hYe
        have hnx₀ : -x₀ ∈ Y := hYs x₀ hx₀
        have hne : -x₀ ≠ x₀ := by
          intro h
          have : x₀ = 0 := by
            have h2 : (2 : ℝ) • x₀ = 0 := by
              rw [two_smul]
              calc x₀ + x₀ = x₀ + -x₀ := by rw [h]
                _ = 0 := add_neg_cancel x₀
            exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
          exact hY0 (this ▸ hx₀)
        let Y' : Finset (Rn n) := (Y.erase x₀).erase (-x₀)
        have hnx₀_in : -x₀ ∈ Y.erase x₀ := Finset.mem_erase.mpr ⟨hne, hnx₀⟩
        have hY'card : Y'.card + 2 = Y.card := by
          have h1 : (Y.erase x₀).card + 1 = Y.card := Finset.card_erase_add_one hx₀
          have h2 : Y'.card + 1 = (Y.erase x₀).card := Finset.card_erase_add_one hnx₀_in
          omega
        have hY'symm : ∀ y ∈ Y', -y ∈ Y' := by
          intro y hy
          simp only [Y', Finset.mem_erase] at hy ⊢
          refine ⟨fun h ↦ hy.2.1 (by simpa using congrArg Neg.neg h),
            fun h ↦ hy.1 (by simpa using congrArg Neg.neg h), hYs y hy.2.2⟩
        have hY'0 : (0 : Rn n) ∉ Y' := fun h ↦ hY0 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
        obtain ⟨m', u', hm', hu'mem, hu'cov⟩ := ih Y'.card (by omega) Y' rfl hY'symm hY'0
        let u : Fin (m' + 1) → Rn n := fun i ↦
          if hi : i.val < m' then u' ⟨i.val, hi⟩ else x₀
        refine ⟨m' + 1, u, by omega, fun i ↦ ?_, fun x hx ↦ ?_⟩
        · dsimp only [u]
          split_ifs with hi
          · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hu'mem _))
          · exact hx₀
        · by_cases hxx₀ : x = x₀
          · refine ⟨⟨m', Nat.lt_succ_self m'⟩, Or.inl ?_⟩
            simp [u, hxx₀]
          · by_cases hxnx₀ : x = -x₀
            · refine ⟨⟨m', Nat.lt_succ_self m'⟩, Or.inr ?_⟩
              simp [u, hxnx₀]
            · have hxY' : x ∈ Y' :=
                Finset.mem_erase.mpr ⟨hxnx₀, Finset.mem_erase.mpr ⟨hxx₀, hx⟩⟩
              obtain ⟨j, hj⟩ := hu'cov x hxY'
              refine ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, ?_⟩
              simpa [u, j.isLt] using hj
  exact hstrong X.card X rfl hX_symm h0

end

end HadwigerHighDim
