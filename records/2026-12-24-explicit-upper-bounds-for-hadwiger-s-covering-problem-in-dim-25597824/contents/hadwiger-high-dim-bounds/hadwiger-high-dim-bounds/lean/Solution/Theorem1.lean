import Solution.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Combination
import Mathlib.Algebra.Polynomial.Roots

open Set Metric Filter MeasureTheory
open scoped Topology Pointwise ENNReal

namespace HadwigerHighDim

namespace Theorem1

noncomputable section

/-- An admissible centrally symmetric `1`-separated subset of `∂K` in the Minkowski norm `gauge K`. -/
def IsAdmSymmPacking {n : ℕ} (K : Set (Rn n)) (X : Finset (Rn n)) : Prop :=
  (∀ x ∈ X, x ∈ frontier K) ∧
  (∀ x ∈ X, -x ∈ X) ∧
  (∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ gauge K (x - y))

/-- A strictly exposed point of `K`. -/
def IsExposedPoint {n : ℕ} (K : Set (Rn n)) (e : Rn n) : Prop :=
  e ∈ K ∧ ∃ u : Rn n, ∀ z ∈ K, z ≠ e → inner ℝ u z < inner ℝ u e

lemma three_pow_odd (n : ℕ) : 3 ^ n % 2 = 1 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [pow_succ]; omega

lemma three_pow_ge_nine {n : ℕ} (hn : 2 ≤ n) : 9 ≤ 3 ^ n := by
  have h1 : 3 ^ 2 ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  norm_num at h1
  exact h1

lemma two_mul_half_three_pow_sub_three {n : ℕ} (hn : 2 ≤ n) :
    2 * ((3 ^ n - 3) / 2) = 3 ^ n - 3 := by
  have hodd := three_pow_odd n
  have hge := three_pow_ge_nine hn
  omega

/-- Volume packing bound: every `1`-separated subset of `∂K` has cardinality at most `3^n - 1`. -/
lemma card_le_three_pow_sub_one {n : ℕ} {K : Set (Rn n)} (hK : IsConvexBody K)
    (hK_symm : IsSymm K) {X : Finset (Rn n)} (hX : IsAdmSymmPacking K X) :
    X.card ≤ 3 ^ n - 1 := by
  have h0 : (0 : Rn n) ∈ interior K := zero_mem_interior_of_symm hK hK_symm
  let f : Rn n → Set (Rn n) := fun x ↦ (fun k : Rn n ↦ x + (1 / 2 : ℝ) • k) '' interior K
  have hf_open : ∀ x : Rn n, IsOpen (f x) := fun x ↦ by
    let e : Rn n ≃ₜ Rn n := (Homeomorph.smulOfNeZero (1 / 2 : ℝ) (by norm_num)).trans
      (Homeomorph.addLeft x)
    exact e.isOpenMap _ isOpen_interior
  have hf_vol : ∀ x : Rn n, volume (f x) = ENNReal.ofReal ((1 / 2 : ℝ) ^ n) * volume K := fun x ↦ by
    have heq : f x =
        (fun z : Rn n ↦ z + x) '' ((fun k : Rn n ↦ (1 / 2 : ℝ) • k) '' interior K) := by
      ext z
      simp only [f, mem_image]
      constructor
      · rintro ⟨k, hk, rfl⟩; exact ⟨(1 / 2 : ℝ) • k, ⟨k, hk, rfl⟩, by abel⟩
      · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩; exact ⟨k, hk, by abel⟩
    rw [heq, volume_translate_image, volume_smul_image_of_nonneg (by norm_num),
      volume_interior_eq hK]
  have hf_disj : PairwiseDisjoint (X : Set (Rn n)) f := by
    intro x hx y hy hxy
    rw [Function.onFun, Set.disjoint_left]
    rintro z ⟨k₁, hk₁, rfl⟩ ⟨k₂, hk₂, hkeq⟩
    have hdiff : x - y = (1 / 2 : ℝ) • (k₂ + -k₁) := by
      have h1 : x + (1 / 2 : ℝ) • k₁ = y + (1 / 2 : ℝ) • k₂ := hkeq.symm
      rw [smul_add, smul_neg]
      calc x - y = (x + (1 / 2 : ℝ) • k₁) - (y + (1 / 2 : ℝ) • k₁) := by abel
        _ = (y + (1 / 2 : ℝ) • k₂) - (y + (1 / 2 : ℝ) • k₁) := by rw [h1]
        _ = (1 / 2 : ℝ) • k₂ + -((1 / 2 : ℝ) • k₁) := by abel
    have hg_lt : gauge K (x - y) < 1 := by
      rw [hdiff, gauge_smul_of_nonneg (by norm_num), smul_eq_mul]
      have htri := gauge_add_le_of_body hK h0 k₂ (-k₁)
      rw [gauge_neg_of_symm hK_symm] at htri
      have hk1 : gauge K k₁ < 1 := (gauge_lt_one_iff hK h0 k₁).mpr hk₁
      have hk2 : gauge K k₂ < 1 := (gauge_lt_one_iff hK h0 k₂).mpr hk₂
      linarith
    linarith [hX.2.2 x hx y hy hxy]
  have hf_sub : ⋃ x ∈ X, f x ⊆
      ((fun k : Rn n ↦ (3 / 2 : ℝ) • k) '' K) \ ((fun k : Rn n ↦ (1 / 2 : ℝ) • k) '' K) := by
    intro z hz
    simp only [mem_iUnion, exists_prop] at hz
    obtain ⟨x, hxX, k, hk, rfl⟩ := hz
    have hgx : gauge K x = 1 := (gauge_eq_one_iff hK h0 x).mpr (hX.1 x hxX)
    have hgk : gauge K k < 1 := (gauge_lt_one_iff hK h0 k).mpr hk
    rw [Set.mem_sdiff, mem_smul_iff_gauge_le hK h0 (by norm_num),
      mem_smul_iff_gauge_le hK h0 (by norm_num)]
    constructor
    · have htri := gauge_add_le_of_body hK h0 x ((1 / 2 : ℝ) • k)
      rw [gauge_smul_of_nonneg (by norm_num), smul_eq_mul, hgx] at htri
      linarith
    · push Not
      have htri : gauge K x ≤ gauge K (x + (1 / 2 : ℝ) • k) + gauge K (-((1 / 2 : ℝ) • k)) := by
        simpa [add_neg_cancel_right] using
          gauge_add_le_of_body hK h0 (x + (1 / 2 : ℝ) • k) (-((1 / 2 : ℝ) • k))
      rw [gauge_neg_of_symm hK_symm, gauge_smul_of_nonneg (by norm_num), smul_eq_mul, hgx] at htri
      linarith
  have hsub_half : (fun k : Rn n ↦ (1 / 2 : ℝ) • k) '' K ⊆
      (fun k : Rn n ↦ (3 / 2 : ℝ) • k) '' K := by
    intro z hz
    rw [mem_smul_iff_gauge_le hK h0 (by norm_num)] at hz ⊢
    linarith
  have hmeas_union : volume (⋃ x ∈ X, f x) =
      (X.card : ℝ≥0∞) * (ENNReal.ofReal ((1 / 2 : ℝ) ^ n) * volume K) := by
    rw [measure_biUnion_finset hf_disj (fun x _ ↦ (hf_open x).measurableSet)]
    simp [hf_vol]
  have hmeas_shell : volume (((fun k : Rn n ↦ (3 / 2 : ℝ) • k) '' K) \
      ((fun k : Rn n ↦ (1 / 2 : ℝ) • k) '' K)) =
      (((3 ^ n - 1 : ℕ) : ℝ≥0∞)) * (ENNReal.ofReal ((1 / 2 : ℝ) ^ n) * volume K) := by
    have hKhalf : IsConvexBody ((fun k : Rn n ↦ (1 / 2 : ℝ) • k) '' K) :=
      isConvexBody_smul hK (by norm_num)
    rw [measure_sdiff hsub_half hKhalf.measurableSet.nullMeasurableSet
      (volume_convexBody_ne_top hKhalf),
      volume_smul_image_of_nonneg (by norm_num), volume_smul_image_of_nonneg (by norm_num)]
    have hdiff_eq : (3 / 2 : ℝ) ^ n - (1 / 2 : ℝ) ^ n = ((3 ^ n - 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n := by
      have h1le : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by norm_num)
      rw [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      rw [div_pow, div_pow, one_pow]
      ring
    rw [← ENNReal.sub_mul (fun _ _ ↦ volume_convexBody_ne_top hK),
      ← ENNReal.ofReal_sub _ (by positivity), hdiff_eq,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_assoc]
  have hle_meas : (X.card : ℝ≥0∞) * (ENNReal.ofReal ((1 / 2 : ℝ) ^ n) * volume K) ≤
      (((3 ^ n - 1 : ℕ) : ℝ≥0∞)) * (ENNReal.ofReal ((1 / 2 : ℝ) ^ n) * volume K) := by
    rw [← hmeas_union, ← hmeas_shell]
    exact measure_mono hf_sub
  have hpos : 0 < (ENNReal.ofReal ((1 / 2 : ℝ) ^ n) * volume K).toReal := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    exact mul_pos (by positivity)
      (ENNReal.toReal_pos (volume_convexBody_pos hK).ne' (volume_convexBody_ne_top hK))
  have htop : ENNReal.ofReal ((1 / 2 : ℝ) ^ n) * volume K ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (volume_convexBody_ne_top hK)
  have hle_real := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) htop) hle_meas
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hle_real hpos
  have hcard_r : (X.card : ℝ) ≤ ((3 ^ n - 1 : ℕ) : ℝ) := by nlinarith
  exact_mod_cast hcard_r

/-- Tiling identity when `X.card = 3^n - 1`: `(3/2) K ⊆ ⋃_{x ∈ {0} ∪ X} (x + (1/2) K)`. -/
lemma tiling_of_card_eq {n : ℕ} {K : Set (Rn n)} (hK : IsConvexBody K) (hK_symm : IsSymm K)
    {X : Finset (Rn n)} (hX : IsAdmSymmPacking K X) (hcard : X.card = 3 ^ n - 1) :
    (fun k : Rn n ↦ (3 / 2 : ℝ) • k) '' K ⊆
      ⋃ x ∈ insert (0 : Rn n) X, (fun k : Rn n ↦ x + (1 / 2 : ℝ) • k) '' K := by
  have h0 : (0 : Rn n) ∈ interior K := zero_mem_interior_of_symm hK hK_symm
  have h0_notin : (0 : Rn n) ∉ X := fun h ↦ by
    have := hX.1 0 h
    rw [convexBody_frontier_eq hK] at this
    exact this.2 h0
  let P : Finset (Rn n) := insert 0 X
  have hP_card : P.card = 3 ^ n := by
    rw [Finset.card_insert_of_notMem h0_notin, hcard]
    have h1 : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by norm_num)
    omega
  let fInt : Rn n → Set (Rn n) := fun x ↦ (fun k : Rn n ↦ x + (1 / 2 : ℝ) • k) '' interior K
  let fCl : Rn n → Set (Rn n) := fun x ↦ (fun k : Rn n ↦ x + (1 / 2 : ℝ) • k) '' K
  have hfInt_open : ∀ x, IsOpen (fInt x) := fun x ↦ by
    let e : Rn n ≃ₜ Rn n := (Homeomorph.smulOfNeZero (1 / 2 : ℝ) (by norm_num)).trans
      (Homeomorph.addLeft x)
    exact e.isOpenMap _ isOpen_interior
  have hfInt_vol : ∀ x, volume (fInt x) = ENNReal.ofReal ((1 / 2 : ℝ) ^ n) * volume K := fun x ↦ by
    have heq : fInt x =
        (fun z : Rn n ↦ z + x) '' ((fun k : Rn n ↦ (1 / 2 : ℝ) • k) '' interior K) := by
      ext z; simp only [fInt, mem_image]
      constructor
      · rintro ⟨k, hk, rfl⟩; exact ⟨(1 / 2 : ℝ) • k, ⟨k, hk, rfl⟩, by abel⟩
      · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩; exact ⟨k, hk, by abel⟩
    rw [heq, volume_translate_image, volume_smul_image_of_nonneg (by norm_num),
      volume_interior_eq hK]
  have hfInt_disj : PairwiseDisjoint (P : Set (Rn n)) fInt := by
    intro x hx y hy hxy
    rw [Function.onFun, Set.disjoint_left]
    rintro z ⟨k₁, hk₁, rfl⟩ ⟨k₂, hk₂, hkeq⟩
    have hsep : 1 ≤ gauge K (x - y) := by
      simp only [P, Finset.coe_insert, mem_insert_iff, Finset.mem_coe] at hx hy
      rcases hx with rfl | hxX <;> rcases hy with rfl | hyX
      · exact absurd rfl hxy
      · rw [zero_sub, gauge_neg_of_symm hK_symm, (gauge_eq_one_iff hK h0 y).mpr (hX.1 y hyX)]
      · rw [sub_zero, (gauge_eq_one_iff hK h0 x).mpr (hX.1 x hxX)]
      · exact hX.2.2 x hxX y hyX hxy
    have hdiff : x - y = (1 / 2 : ℝ) • (k₂ + -k₁) := by
      have h1 : x + (1 / 2 : ℝ) • k₁ = y + (1 / 2 : ℝ) • k₂ := hkeq.symm
      rw [smul_add, smul_neg]
      calc x - y = (x + (1 / 2 : ℝ) • k₁) - (y + (1 / 2 : ℝ) • k₁) := by abel
        _ = (y + (1 / 2 : ℝ) • k₂) - (y + (1 / 2 : ℝ) • k₁) := by rw [h1]
        _ = (1 / 2 : ℝ) • k₂ + -((1 / 2 : ℝ) • k₁) := by abel
    have hg_lt : gauge K (x - y) < 1 := by
      rw [hdiff, gauge_smul_of_nonneg (by norm_num), smul_eq_mul]
      have htri := gauge_add_le_of_body hK h0 k₂ (-k₁)
      rw [gauge_neg_of_symm hK_symm] at htri
      have hk1 : gauge K k₁ < 1 := (gauge_lt_one_iff hK h0 k₁).mpr hk₁
      have hk2 : gauge K k₂ < 1 := (gauge_lt_one_iff hK h0 k₂).mpr hk₂
      linarith
    linarith
  have hfInt_sub : ⋃ x ∈ P, fInt x ⊆ (fun k : Rn n ↦ (3 / 2 : ℝ) • k) '' K := by
    intro z hz
    simp only [mem_iUnion, exists_prop] at hz
    obtain ⟨x, hxP, k, hk, rfl⟩ := hz
    rw [mem_smul_iff_gauge_le hK h0 (by norm_num)]
    have hgx : gauge K x ≤ 1 := by
      simp only [P, Finset.mem_insert] at hxP
      rcases hxP with rfl | hxX
      · simp [gauge_zero]
      · exact ((gauge_eq_one_iff hK h0 x).mpr (hX.1 x hxX)).le
    have hgk : gauge K k < 1 := (gauge_lt_one_iff hK h0 k).mpr hk
    have htri := gauge_add_le_of_body hK h0 x ((1 / 2 : ℝ) • k)
    rw [gauge_smul_of_nonneg (by norm_num), smul_eq_mul] at htri
    linarith
  have hU_vol : volume (⋃ x ∈ P, fInt x) = volume ((fun k : Rn n ↦ (3 / 2 : ℝ) • k) '' K) := by
    rw [measure_biUnion_finset hfInt_disj (fun x _ ↦ (hfInt_open x).measurableSet)]
    simp only [hfInt_vol, Finset.sum_const, nsmul_eq_mul, hP_card]
    rw [volume_smul_image_of_nonneg (by norm_num), ← mul_assoc]
    congr 1
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    rw [Nat.cast_pow, Nat.cast_ofNat, div_pow, div_pow, one_pow]
    ring
  let R : Set (Rn n) := ((fun k : Rn n ↦ (3 / 2 : ℝ) • k) '' interior K) \ (⋃ x ∈ P, fCl x)
  have hR_open : IsOpen R := by
    have hbig_open : IsOpen ((fun k : Rn n ↦ (3 / 2 : ℝ) • k) '' interior K) := by
      rw [← interior_smul_image (by norm_num : (0 : ℝ) < 3 / 2)]
      exact isOpen_interior
    have hcl_closed : IsClosed (⋃ x ∈ P, fCl x) := by
      refine isClosed_biUnion_finset fun x _ ↦ ?_
      have hc : Continuous fun k : Rn n ↦ x + (1 / 2 : ℝ) • k :=
        continuous_const.add (continuous_const_smul (1 / 2 : ℝ))
      exact (hK.isCompact.image hc).isClosed
    exact hbig_open.sdiff hcl_closed
  have hR_disj : Disjoint R (⋃ x ∈ P, fInt x) := by
    rw [Set.disjoint_left]
    intro z hzR hzU
    apply hzR.2
    simp only [mem_iUnion, exists_prop] at hzU ⊢
    obtain ⟨x, hxP, k, hk, rfl⟩ := hzU
    exact ⟨x, hxP, k, interior_subset hk, rfl⟩
  have hR_sub : R ⊆ (fun k : Rn n ↦ (3 / 2 : ℝ) • k) '' K := by
    rintro z ⟨⟨k, hk, rfl⟩, _⟩
    exact ⟨k, interior_subset hk, rfl⟩
  have hR_vol : volume R = 0 := by
    have hU_meas : MeasurableSet (⋃ x ∈ P, fInt x) :=
      Finset.measurableSet_biUnion P fun x _ ↦ (hfInt_open x).measurableSet
    have hsum : volume R + volume (⋃ x ∈ P, fInt x) ≤
        volume ((fun k : Rn n ↦ (3 / 2 : ℝ) • k) '' K) := by
      rw [← measure_union hR_disj hU_meas]
      exact measure_mono (union_subset hR_sub hfInt_sub)
    rw [hU_vol] at hsum
    have hfin : volume ((fun k : Rn n ↦ (3 / 2 : ℝ) • k) '' K) ≠ ⊤ :=
      volume_convexBody_ne_top (isConvexBody_smul hK (by norm_num))
    exact le_antisymm (by
      by_contra hpos
      have hgt : 0 < volume R := pos_iff_ne_zero.mpr (fun h ↦ hpos (le_of_eq h))
      have hlt := ENNReal.add_lt_add_right hfin hgt
      rw [zero_add] at hlt
      exact not_lt_of_ge hsum hlt) bot_le
  have hR_empty : R = ∅ := by
    by_contra hne
    obtain ⟨z, hz⟩ := nonempty_iff_ne_empty.mpr hne
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hR_open.mem_nhds hz)
    have hpos : 0 < volume R :=
      lt_of_lt_of_le (Metric.measure_ball_pos volume z hr) (measure_mono hball)
    rw [hR_vol] at hpos
    exact lt_irrefl 0 hpos
  have hint_sub : (fun k : Rn n ↦ (3 / 2 : ℝ) • k) '' interior K ⊆ ⋃ x ∈ P, fCl x := by
    intro z hz
    by_contra hnot
    have : z ∈ R := ⟨hz, hnot⟩
    rw [hR_empty] at this
    exact this
  have hcl_closed : IsClosed (⋃ x ∈ P, fCl x) := by
    refine isClosed_biUnion_finset fun x _ ↦ ?_
    have hc : Continuous fun k : Rn n ↦ x + (1 / 2 : ℝ) • k :=
      continuous_const.add (continuous_const_smul (1 / 2 : ℝ))
    exact (hK.isCompact.image hc).isClosed
  have h32_body : IsConvexBody ((fun k : Rn n ↦ (3 / 2 : ℝ) • k) '' K) :=
    isConvexBody_smul hK (by norm_num)
  rw [← convexBody_closure_interior h32_body, interior_smul_image (by norm_num : (0 : ℝ) < 3 / 2)]
  exact closure_minimal hint_sub hcl_closed

/-- Any farthest point of `K` from `y` is a strictly exposed point of `K`. -/
lemma isExposedPoint_of_max_dist_sq {n : ℕ} {K : Set (Rn n)} {y e : Rn n}
    (heK : e ∈ K) (hmax : ∀ z ∈ K, ‖z - y‖ ^ 2 ≤ ‖e - y‖ ^ 2) :
    IsExposedPoint K e := by
  refine ⟨heK, e - y, fun z hz hze ↦ ?_⟩
  have hle := hmax z hz
  have hexp : ‖z - y‖ ^ 2 = ‖e - y‖ ^ 2 + 2 * inner ℝ (e - y) (z - e) + ‖z - e‖ ^ 2 := by
    have hsub : z - y = (e - y) + (z - e) := by abel
    rw [hsub, norm_add_sq_real]
  have hpos : 0 < ‖z - e‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hze))
  have hneg : inner ℝ (e - y) (z - e) < 0 := by linarith
  rw [inner_sub_right] at hneg
  linarith

/-- Every exposed point of `K` lies in `X` under the tiling identity (for `n ≥ 1`). -/
lemma exposed_mem_of_tiling {n : ℕ} (hn : 1 ≤ n) {K : Set (Rn n)} (hK : IsConvexBody K)
    (hK_symm : IsSymm K) {X : Finset (Rn n)} (hX : IsAdmSymmPacking K X)
    (htile : (fun k : Rn n ↦ (3 / 2 : ℝ) • k) '' K ⊆
      ⋃ x ∈ insert (0 : Rn n) X, (fun k : Rn n ↦ x + (1 / 2 : ℝ) • k) '' K)
    {e : Rn n} (he : IsExposedPoint K e) : e ∈ X := by
  have h0 : (0 : Rn n) ∈ interior K := zero_mem_interior_of_symm hK hK_symm
  obtain ⟨heK, u, hu⟩ := he
  have hmem := htile ⟨e, heK, rfl⟩
  simp only [mem_iUnion, exists_prop] at hmem
  obtain ⟨x, hxP, k, hkK, hxeq⟩ := hmem
  have hxK : x ∈ K := by
    simp only [Finset.mem_insert] at hxP
    rcases hxP with rfl | hxX
    · exact interior_subset h0
    · exact (convexBody_frontier_eq hK ▸ hX.1 x hxX).1
  have hux : inner ℝ u x ≤ inner ℝ u e := by
    by_cases h : x = e
    · rw [h]
    · exact (hu x hxK h).le
  have huk : inner ℝ u k ≤ inner ℝ u e := by
    by_cases h : k = e
    · rw [h]
    · exact (hu k hkK h).le
  have hsum : inner ℝ u x + (1 / 2 : ℝ) * inner ℝ u k = (3 / 2 : ℝ) * inner ℝ u e := by
    have := congrArg (inner ℝ u) hxeq
    dsimp only at this
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at this
    exact this
  have hxe : x = e := by
    by_contra hne
    have hlt := hu x hxK hne
    linarith
  have he_ne0 : e ≠ 0 := by
    intro h0e
    subst h0e
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
    let v : Rn n := EuclideanSpace.single ⟨0, hn⟩ (r / 2)
    have hv_norm : ‖v‖ = r / 2 := by
      simp [v]
      exact hr.le
    have hvK : v ∈ K := by
      apply hball
      rw [Metric.mem_ball, dist_zero_right, hv_norm]
      linarith
    have hnvK : -v ∈ K := hK_symm v hvK
    have hv0 : v ≠ 0 := by
      intro h
      have h1 : ‖v‖ = 0 := by rw [h, norm_zero]
      linarith
    have hnv0 : -v ≠ 0 := neg_ne_zero.mpr hv0
    have hlt1 := hu v hvK hv0
    have hlt2 := hu (-v) hnvK hnv0
    rw [inner_zero_right] at hlt1 hlt2
    rw [inner_neg_right] at hlt2
    linarith
  subst hxe
  simp only [Finset.mem_insert] at hxP
  exact hxP.resolve_left he_ne0

/-- If a finite set `E ⊆ K` contains all exposed points of a compact convex set `K`, then
`K = convexHull ℝ E`. -/
lemma eq_convexHull_of_exposed_subset {n : ℕ} {K : Set (Rn n)} (hK : IsConvexBody K)
    {E : Finset (Rn n)} (hEK : (E : Set (Rn n)) ⊆ K)
    (hexp : ∀ e, IsExposedPoint K e → e ∈ E) :
    K = convexHull ℝ (E : Set (Rn n)) := by
  apply Subset.antisymm _ (convexHull_min hEK hK.convex)
  intro p hpK
  by_contra hpnot
  have hconv_comp : IsCompact (convexHull ℝ (E : Set (Rn n))) :=
    Set.Finite.isCompact_convexHull (𝕜 := ℝ) E.finite_toSet
  obtain ⟨f, c, hfc, hcfp⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (E : Set (Rn n))) hconv_comp.isClosed hpnot
  let u : Rn n := (InnerProductSpace.toDual ℝ (Rn n)).symm f
  have hu : ∀ z : Rn n, inner ℝ u z = f z := fun z ↦ by simp [u]
  let δ : ℝ := f p - c
  have hδ : 0 < δ := sub_pos.mpr hcfp
  obtain ⟨D, hD⟩ := hK.isCompact.isBounded.subset_closedBall p
  have hD0 : 0 ≤ D := by
    have := hD hpK
    simpa using this
  let R : ℝ := D ^ 2 / (2 * δ) + 1
  have hR0 : 0 < R := by positivity
  let y : Rn n := p - R • u
  obtain ⟨e, heK, he_max⟩ := hK.isCompact.exists_isMaxOn hK.nonempty
    (((continuous_id.sub continuous_const).norm.pow 2) : Continuous fun z : Rn n ↦ ‖z - y‖ ^ 2).continuousOn
  have heE : e ∈ E := hexp e (isExposedPoint_of_max_dist_sq heK fun z hz ↦ he_max hz)
  have he_lt_c : inner ℝ u e < c := by
    rw [hu e]
    exact hfc e (subset_convexHull ℝ (E : Set (Rn n)) heE)
  have he_sub : inner ℝ u (e - p) ≤ -δ := by
    rw [inner_sub_right, hu p]
    dsimp only [δ]
    linarith
  have he_dist : ‖e - p‖ ≤ D := by
    have := hD heK
    simpa [Metric.mem_closedBall, dist_eq_norm] using this
  have hpe_le : ‖p - y‖ ^ 2 ≤ ‖e - y‖ ^ 2 := he_max hpK
  have hpy : p - y = R • u := by dsimp only [y]; abel
  have hey_eq : e - y = (e - p) + R • u := by dsimp only [y]; abel
  have hey_sq : ‖e - y‖ ^ 2 = ‖e - p‖ ^ 2 + 2 * R * inner ℝ u (e - p) + ‖p - y‖ ^ 2 := by
    rw [hey_eq, norm_add_sq_real, hpy, real_inner_comm (R • u) (e - p), real_inner_smul_left]
    ring
  have hD2 : ‖e - p‖ ^ 2 ≤ D ^ 2 := by nlinarith [norm_nonneg (e - p)]
  have hRδ : D ^ 2 < 2 * R * δ := by
    dsimp only [R]
    have hmul : 2 * (D ^ 2 / (2 * δ) + 1) * δ = D ^ 2 + 2 * δ := by field_simp [hδ.ne']
    linarith
  nlinarith

/-- Vandermonde hyperplane-avoidance lemma: for any finite set of nonzero vectors in `ℝⁿ`,
there exists a vector not orthogonal to any of them. -/
lemma exists_inner_ne_zero_finset {n : ℕ} (A : Finset (Rn n)) (hA : ∀ a ∈ A, a ≠ 0) :
    ∃ v : Rn n, ∀ a ∈ A, inner ℝ v a ≠ 0 := by
  classical
  let P : Rn n → Polynomial ℝ := fun a ↦
    ∑ i : Fin n, Polynomial.C (a i) * Polynomial.X ^ (i : ℕ)
  have hP_ne : ∀ a ∈ A, P a ≠ 0 := by
    intro a ha hPa
    apply hA a ha
    ext i
    have hcoeff : (P a).coeff (i : ℕ) = 0 := by rw [hPa, Polynomial.coeff_zero]
    rw [Polynomial.finsetSum_coeff] at hcoeff
    have hsingle : ∑ j : Fin n, (Polynomial.C (a j) * Polynomial.X ^ (j : ℕ)).coeff (i : ℕ) = a i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hji (Fin.ext h.symm)
        simp [hne]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsingle] at hcoeff
    exact hcoeff
  let bad : Finset ℝ := A.biUnion fun a ↦ (P a).roots.toFinset
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  let v : Rn n := (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i : Fin n ↦ t ^ (i : ℕ))
  refine ⟨v, fun a ha heq ↦ ?_⟩
  have heval : Polynomial.eval t (P a) = 0 := by
    have hinner : inner ℝ v a = ∑ i : Fin n, a i * t ^ (i : ℕ) := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [v, RCLike.inner_apply, conj_trivial]
    rw [Polynomial.eval_finsetSum]
    have hsum_eq : ∑ i : Fin n, Polynomial.eval t (Polynomial.C (a i) * Polynomial.X ^ (i : ℕ)) =
        inner ℝ v a := by
      rw [hinner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp
    rw [hsum_eq, heq]
  have hroot : t ∈ (P a).roots := (Polynomial.mem_roots (hP_ne a ha)).mpr heval
  apply ht
  exact Finset.mem_biUnion.mpr ⟨a, ha, Multiset.mem_toFinset.mpr hroot⟩

/-- In `ℝⁿ` with `n ≥ 2`, a convex body is never contained in a line segment `segment ℝ a b`. -/
lemma not_subset_segment_of_isConvexBody {n : ℕ} (hn : 2 ≤ n) {K : Set (Rn n)}
    (hK : IsConvexBody K) (a b : Rn n) : ¬ (K ⊆ segment ℝ a b) := by
  intro hsub
  obtain ⟨p, hp⟩ := hK.interior_nonempty
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by intro h; exact absurd (congrArg Fin.val h) (by norm_num)
  let w : Rn n := b - a
  let d : Rn n :=
    if w i₀ = 0 then EuclideanSpace.single i₀ 1
    else (-w i₁) • EuclideanSpace.single i₀ 1 + (w i₀) • EuclideanSpace.single i₁ 1
  have hd_ne : d ≠ 0 := by
    dsimp only [d]
    split_ifs with h0
    · intro h
      have := congrArg (fun v : Rn n ↦ v i₀) h
      simp at this
    · intro h
      have := congrArg (fun v : Rn n ↦ v i₁) h
      simp [hi01.symm] at this
      exact h0 this
  have hd_ortho : inner ℝ d w = 0 := by
    dsimp only [d]
    split_ifs with h0
    · rw [EuclideanSpace.inner_single_left]; simp [h0]
    · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
      simp; ring
  have hdn : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
  let q : Rn n := p + (r / (2 * ‖d‖)) • d
  have hqK : q ∈ K := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    have : r / (2 * ‖d‖) * ‖d‖ = r / 2 := by field_simp [hdn.ne']
    linarith
  have hp_seg : p ∈ segment ℝ a b := hsub (interior_subset hp)
  have hq_seg : q ∈ segment ℝ a b := hsub hqK
  obtain ⟨t₁, s₁, _, _, hts₁, hp_eq⟩ := hp_seg
  obtain ⟨t₂, s₂, _, _, hts₂, hq_eq⟩ := hq_seg
  have hqp : q - p = (s₂ - s₁) • w := by
    have h1 : p = a + s₁ • w := by
      have : t₁ = 1 - s₁ := by linarith
      rw [← hp_eq, this, sub_smul, one_smul]
      dsimp only [w]; rw [smul_sub]; abel
    have h2 : q = a + s₂ • w := by
      have : t₂ = 1 - s₂ := by linarith
      rw [← hq_eq, this, sub_smul, one_smul]
      dsimp only [w]; rw [smul_sub]; abel
    rw [h1, h2, sub_smul]; abel
  have hqp' : q - p = (r / (2 * ‖d‖)) • d := by dsimp only [q]; abel
  have hinner : inner ℝ d (q - p) = 0 := by
    rw [hqp, real_inner_smul_right, hd_ortho, mul_zero]
  rw [hqp', real_inner_smul_right, real_inner_self_eq_norm_sq] at hinner
  have hpos : 0 < r / (2 * ‖d‖) * ‖d‖ ^ 2 := by positivity
  linarith

/-- Under the tiling identity for `n ≥ 2`, there exists a point in `X` that is NOT an exposed
point of `K` (constructed on an exposed edge `segment ℝ e₀ e₁`). -/
lemma exists_non_exposed_of_tiling {n : ℕ} (hn : 2 ≤ n) {K : Set (Rn n)} (hK : IsConvexBody K)
    (hK_symm : IsSymm K) {X : Finset (Rn n)} (hX : IsAdmSymmPacking K X)
    (htile : (fun k : Rn n ↦ (3 / 2 : ℝ) • k) '' K ⊆
      ⋃ x ∈ insert (0 : Rn n) X, (fun k : Rn n ↦ x + (1 / 2 : ℝ) • k) '' K)
    {E : Finset (Rn n)} (hEX : E ⊆ X)
    (hE_exp : ∀ e ∈ E, IsExposedPoint K e)
    (hK_hull : K = convexHull ℝ (E : Set (Rn n))) :
    ∃ x ∈ X, x ∉ E := by
  classical
  have h0 : (0 : Rn n) ∈ interior K := zero_mem_interior_of_symm hK hK_symm
  have hE_ne : E.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    rw [Finset.coe_empty, convexHull_empty] at hK_hull
    obtain ⟨p, hp⟩ := hK.nonempty
    rw [hK_hull] at hp
    exact hp
  obtain ⟨e₀, he₀E⟩ := hE_ne
  obtain ⟨he₀K, u₀, hu₀⟩ := hE_exp e₀ he₀E
  let E' : Finset (Rn n) := E.erase e₀
  have hE'_ne : E'.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hEsub : (E : Set (Rn n)) ⊆ segment ℝ e₀ e₀ := by
      intro e he
      by_cases hee₀ : e = e₀
      · rw [hee₀]; exact left_mem_segment ℝ e₀ e₀
      · have : e ∈ E' := Finset.mem_erase.mpr ⟨hee₀, he⟩
        rw [h] at this; exact absurd this (Finset.notMem_empty e)
    have hKsub : K ⊆ segment ℝ e₀ e₀ := by
      rw [hK_hull]
      exact convexHull_min hEsub (convex_segment e₀ e₀)
    exact not_subset_segment_of_isConvexBody hn hK e₀ e₀ hKsub
  let M₀ : ℝ := inner ℝ u₀ e₀
  let α : Rn n → ℝ := fun e ↦ M₀ - inner ℝ u₀ e
  have hα_pos : ∀ e ∈ E', 0 < α e := by
    intro e he
    have heE : e ∈ E := Finset.mem_of_mem_erase he
    have hne : e ≠ e₀ := Finset.ne_of_mem_erase he
    have heK : e ∈ K := (hE_exp e heE).1
    exact sub_pos.mpr (hu₀ e heK hne)
  let w : Rn n → Rn n := fun e ↦ (α e)⁻¹ • (e - e₀)
  have hw_ne0 : ∀ e ∈ E', w e ≠ 0 := by
    intro e he
    have hne : e ≠ e₀ := Finset.ne_of_mem_erase he
    exact smul_ne_zero (inv_ne_zero (hα_pos e he).ne') (sub_ne_zero.mpr hne)
  have hw_inj : ∀ e₁ ∈ E', ∀ e₂ ∈ E', e₁ ≠ e₂ → w e₁ ≠ w e₂ := by
    intro e₁ he₁ e₂ he₂ h12 hweq
    have ha1 : 0 < α e₁ := hα_pos e₁ he₁
    have ha2 : 0 < α e₂ := hα_pos e₂ he₂
    have hscaled : ∀ {a b : Rn n}, a ∈ E' → b ∈ E' → a ≠ b → α a ≤ α b → w a = w b → False := by
      intro a b ha hb hab hle hwab
      have ha_pos : 0 < α a := hα_pos a ha
      have hb_pos : 0 < α b := hα_pos b hb
      let t : ℝ := α a / α b
      have ht0 : 0 < t := div_pos ha_pos hb_pos
      have ht1 : t ≤ 1 := (div_le_one hb_pos).mpr hle
      have hcomb : a = (1 - t) • e₀ + t • b := by
        have h1 : a - e₀ = t • (b - e₀) := by
          have := congrArg (fun z : Rn n ↦ α a • z) hwab
          dsimp only [w] at this
          rw [smul_smul, mul_inv_cancel₀ ha_pos.ne', one_smul, smul_smul] at this
          simpa [t, div_eq_mul_inv] using this
        rw [sub_smul, one_smul]
        rw [smul_sub] at h1
        calc a = (a - e₀) + e₀ := by abel
          _ = (t • b - t • e₀) + e₀ := by rw [h1]
          _ = e₀ - t • e₀ + t • b := by abel
      by_cases ht1' : t = 1
      · rw [ht1', sub_self, zero_smul, zero_add, one_smul] at hcomb
        exact hab hcomb
      · have ht_lt : t < 1 := lt_of_le_of_ne ht1 ht1'
        obtain ⟨_, ua, hua⟩ := hE_exp a (Finset.mem_of_mem_erase ha)
        have ha_ne0 : e₀ ≠ a := (Finset.ne_of_mem_erase ha).symm
        have hbK : b ∈ K := (hE_exp b (Finset.mem_of_mem_erase hb)).1
        have hlt1 : inner ℝ ua e₀ < inner ℝ ua a := hua e₀ he₀K ha_ne0
        have hlt2 : inner ℝ ua b < inner ℝ ua a := hua b hbK hab.symm
        have hinner := congrArg (inner ℝ ua) hcomb
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at hinner
        nlinarith
    rcases le_total (α e₁) (α e₂) with hle | hle
    · exact hscaled he₁ he₂ h12 hle hweq
    · exact hscaled he₂ he₁ h12.symm hle hweq.symm
  let A₁ : Finset (Rn n) := E'.image w
  let A₂ : Finset (Rn n) := ((E' ×ˢ E').filter fun p ↦ p.1 ≠ p.2).image fun p ↦ w p.1 - w p.2
  let A : Finset (Rn n) := A₁ ∪ A₂
  have hA_ne0 : ∀ a ∈ A, a ≠ 0 := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha1 | ha2
    · rcases Finset.mem_image.mp ha1 with ⟨e, he, rfl⟩
      exact hw_ne0 e he
    · rcases Finset.mem_image.mp ha2 with ⟨⟨e₁, e₂⟩, hp, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      exact sub_ne_zero.mpr (hw_inj e₁ hp.1.1 e₂ hp.1.2 hp.2)
  obtain ⟨v₀, hv₀⟩ := exists_inner_ne_zero_finset A hA_ne0
  have hv₀_inj : ∀ e₁ ∈ E', ∀ e₂ ∈ E', e₁ ≠ e₂ → inner ℝ v₀ (w e₁) ≠ inner ℝ v₀ (w e₂) := by
    intro e₁ he₁ e₂ he₂ h12 heq
    have hmem : w e₁ - w e₂ ∈ A := Finset.mem_union_right _ <| Finset.mem_image.mpr
      ⟨(e₁, e₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨he₁, he₂⟩, h12⟩, rfl⟩
    apply hv₀ (w e₁ - w e₂) hmem
    rw [inner_sub_right, heq, sub_self]
  obtain ⟨e_any, he_any⟩ := hE'_ne
  have hne_any : inner ℝ v₀ (w e_any) ≠ 0 :=
    hv₀ (w e_any) (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e_any, he_any, rfl⟩))
  let v : Rn n := if 0 < inner ℝ v₀ (w e_any) then v₀ else -v₀
  have hv_pos_ex : ∃ e ∈ E', 0 < inner ℝ v (w e) := by
    refine ⟨e_any, he_any, ?_⟩
    dsimp only [v]
    split_ifs with h
    · exact h
    · rw [inner_neg_left]; linarith [lt_of_le_of_ne (not_lt.mp h) hne_any]
  have hv_inj : ∀ e₁ ∈ E', ∀ e₂ ∈ E', e₁ ≠ e₂ → inner ℝ v (w e₁) ≠ inner ℝ v (w e₂) := by
    intro e₁ he₁ e₂ he₂ h12
    dsimp only [v]
    split_ifs
    · exact hv₀_inj e₁ he₁ e₂ he₂ h12
    · intro h
      rw [inner_neg_left, inner_neg_left] at h
      exact hv₀_inj e₁ he₁ e₂ he₂ h12 (neg_inj.mp h)
  let E'_pos : Finset (Rn n) := E'.filter fun e ↦ 0 < inner ℝ v (w e)
  have hE'_pos_ne : E'_pos.Nonempty := by
    obtain ⟨e, he, hpos⟩ := hv_pos_ex
    exact ⟨e, Finset.mem_filter.mpr ⟨he, hpos⟩⟩
  obtain ⟨e₁, he₁_pos, he₁_max⟩ := Finset.exists_max_image E'_pos (fun e ↦ inner ℝ v (w e)) hE'_pos_ne
  have he₁_E' : e₁ ∈ E' := (Finset.mem_filter.mp he₁_pos).1
  have he₁_E : e₁ ∈ E := Finset.mem_of_mem_erase he₁_E'
  have he₁_ne0 : e₁ ≠ e₀ := Finset.ne_of_mem_erase he₁_E'
  have hvw1_pos : 0 < inner ℝ v (w e₁) := (Finset.mem_filter.mp he₁_pos).2
  let tstar : ℝ := (inner ℝ v (w e₁))⁻¹
  have htstar_pos : 0 < tstar := inv_pos.mpr hvw1_pos
  let ustar : Rn n := u₀ + tstar • v
  let Mstar : ℝ := inner ℝ ustar e₀
  have hustar_diff : ∀ e ∈ E',
      inner ℝ ustar e - Mstar = α e * (tstar * inner ℝ v (w e) - 1) := by
    intro e he
    have ha_ne : α e ≠ 0 := (hα_pos e he).ne'
    have hve : inner ℝ v (e - e₀) = α e * inner ℝ v (w e) := by
      dsimp only [w]
      rw [real_inner_smul_right]
      field_simp [ha_ne]
    dsimp only [Mstar, ustar, α, M₀]
    rw [← inner_sub_right, inner_add_left, real_inner_smul_left, hve, inner_sub_right]
    ring
  have hustar_e₁ : inner ℝ ustar e₁ = Mstar := by
    have h := hustar_diff e₁ he₁_E'
    have hmul : tstar * inner ℝ v (w e₁) = 1 := inv_mul_cancel₀ hvw1_pos.ne'
    rw [hmul, sub_self, mul_zero] at h
    linarith
  have hustar_lt : ∀ e ∈ E, e ≠ e₀ → e ≠ e₁ → inner ℝ ustar e < Mstar := by
    intro e heE hne0 hne1
    have heE' : e ∈ E' := Finset.mem_erase.mpr ⟨hne0, heE⟩
    have hdiff := hustar_diff e heE'
    have ha_pos : 0 < α e := hα_pos e heE'
    have hfac : tstar * inner ℝ v (w e) - 1 < 0 := by
      by_cases hpos : 0 < inner ℝ v (w e)
      · have he_in : e ∈ E'_pos := Finset.mem_filter.mpr ⟨heE', hpos⟩
        have hle : inner ℝ v (w e) ≤ inner ℝ v (w e₁) := he₁_max e he_in
        have hne : inner ℝ v (w e) ≠ inner ℝ v (w e₁) := hv_inj e heE' e₁ he₁_E' hne1
        have hlt : inner ℝ v (w e) < inner ℝ v (w e₁) := lt_of_le_of_ne hle hne
        have hmul : tstar * inner ℝ v (w e) < tstar * inner ℝ v (w e₁) :=
          mul_lt_mul_of_pos_left hlt htstar_pos
        rw [inv_mul_cancel₀ hvw1_pos.ne'] at hmul
        linarith
      · have hle0 : inner ℝ v (w e) ≤ 0 := not_lt.mp hpos
        have hmul : tstar * inner ℝ v (w e) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos htstar_pos.le hle0
        linarith
    have hneg : α e * (tstar * inner ℝ v (w e) - 1) < 0 :=
      mul_neg_of_pos_of_neg ha_pos hfac
    linarith
  have hustar_K_le : ∀ z ∈ K, inner ℝ ustar z ≤ Mstar := by
    intro z hz
    rw [hK_hull, Finset.convexHull_eq] at hz
    obtain ⟨c, hc0, hcsum, hcz⟩ := hz
    rw [← hcz, E.centerMass_eq_of_sum_1 id hcsum, inner_sum]
    calc ∑ e ∈ E, inner ℝ ustar (c e • e)
        = ∑ e ∈ E, c e * inner ℝ ustar e := by
          refine Finset.sum_congr rfl fun e _ ↦ real_inner_smul_right _ _ _
      _ ≤ ∑ e ∈ E, c e * Mstar := by
          refine Finset.sum_le_sum fun e heE ↦ mul_le_mul_of_nonneg_left ?_ (hc0 e heE)
          by_cases h0' : e = e₀
          · subst h0'; rfl
          · by_cases h1' : e = e₁
            · subst h1'; exact hustar_e₁.le
            · exact (hustar_lt e heE h0' h1').le
      _ = Mstar := by rw [← Finset.sum_mul, hcsum, one_mul]
  have hustar_K_eq_seg : ∀ z ∈ K, inner ℝ ustar z = Mstar → z ∈ segment ℝ e₀ e₁ := by
    intro z hz heq
    rw [hK_hull, Finset.convexHull_eq] at hz
    obtain ⟨c, hc0, hcsum, hcz⟩ := hz
    rw [← hcz, E.centerMass_eq_of_sum_1 id hcsum] at heq ⊢
    have hsum_eq : ∑ e ∈ E, c e * (Mstar - inner ℝ ustar e) = 0 := by
      have h1 : ∑ e ∈ E, c e * inner ℝ ustar e = Mstar := by
        rw [inner_sum] at heq
        simpa [real_inner_smul_right] using heq
      calc ∑ e ∈ E, c e * (Mstar - inner ℝ ustar e)
          = (∑ e ∈ E, c e) * Mstar - ∑ e ∈ E, c e * inner ℝ ustar e := by
            simp [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
        _ = 0 := by rw [hcsum, one_mul, h1, sub_self]
    have hterm_nonneg : ∀ e ∈ E, 0 ≤ c e * (Mstar - inner ℝ ustar e) := fun e heE ↦ by
      apply mul_nonneg (hc0 e heE)
      have heK : e ∈ K := (hE_exp e heE).1
      linarith [hustar_K_le e heK]
    have hterm_zero : ∀ e ∈ E, c e * (Mstar - inner ℝ ustar e) = 0 := fun e heE ↦
      (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_eq e heE
    have hc_other : ∀ e ∈ E, e ≠ e₀ → e ≠ e₁ → c e = 0 := by
      intro e heE h0' h1'
      have hpos : 0 < Mstar - inner ℝ ustar e := sub_pos.mpr (hustar_lt e heE h0' h1')
      exact (mul_eq_zero.mp (hterm_zero e heE)).resolve_right hpos.ne'
    have hpair_sub : ({e₀, e₁} : Finset (Rn n)) ⊆ E := by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact he₀E
      · exact he₁_E
    have hsum_pair : ∑ e ∈ ({e₀, e₁} : Finset (Rn n)), c e = 1 := by
      rw [← hcsum]
      refine Finset.sum_subset hpair_sub fun e heE hnot ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact hc_other e heE hnot.1 hnot.2
    have hvec_pair : ∑ e ∈ E, c e • e = ∑ e ∈ ({e₀, e₁} : Finset (Rn n)), c e • e := by
      symm
      refine Finset.sum_subset hpair_sub fun e heE hnot ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      rw [hc_other e heE hnot.1 hnot.2, zero_smul]
    simp only [id_eq]
    rw [hvec_pair, Finset.sum_pair he₁_ne0.symm]
    rw [Finset.sum_pair he₁_ne0.symm] at hsum_pair
    exact ⟨c e₀, c e₁, hc0 e₀ he₀E, hc0 e₁ he₁_E, hsum_pair, rfl⟩
  have hMstar_pos : 0 < Mstar := by
    have hustar_ne : ustar ≠ 0 := by
      intro h0u
      have hsub : K ⊆ segment ℝ e₀ e₁ := by
        intro z hz
        apply hustar_K_eq_seg z hz
        dsimp only [Mstar]
        rw [h0u, inner_zero_left, inner_zero_left]
      exact not_subset_segment_of_isConvexBody hn hK e₀ e₁ hsub
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
    have hun : 0 < ‖ustar‖ := norm_pos_iff.mpr hustar_ne
    let z : Rn n := (r / (2 * ‖ustar‖)) • ustar
    have hzK : z ∈ K := by
      apply hball
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have : r / (2 * ‖ustar‖) * ‖ustar‖ = r / 2 := by field_simp [hun.ne']
      linarith
    have hle := hustar_K_le z hzK
    dsimp only [z] at hle
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at hle
    have hpos : 0 < r / (2 * ‖ustar‖) * ‖ustar‖ ^ 2 := by positivity
    linarith
  have he₁K : e₁ ∈ K := (hE_exp e₁ he₁_E).1
  let mid : Rn n := (1 / 2 : ℝ) • e₀ + (1 / 2 : ℝ) • e₁
  have hmidK : mid ∈ K := hK.convex he₀K he₁K (by norm_num) (by norm_num) (by norm_num)
  have hmem_tile := htile ⟨mid, hmidK, rfl⟩
  simp only [mem_iUnion, exists_prop] at hmem_tile
  obtain ⟨x, hxP, k, hkK, hxeq⟩ := hmem_tile
  have hxK : x ∈ K := by
    simp only [Finset.mem_insert] at hxP
    rcases hxP with rfl | hxX
    · exact interior_subset h0
    · exact (convexBody_frontier_eq hK ▸ hX.1 x hxX).1
  have hinner_mid : inner ℝ ustar ((3 / 2 : ℝ) • mid) = (3 / 2 : ℝ) * Mstar := by
    dsimp only [mid]
    rw [real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      hustar_e₁]
    change (3 / 2 : ℝ) * ((1 / 2 : ℝ) * Mstar + (1 / 2 : ℝ) * Mstar) = _
    ring
  have hinner_eq : inner ℝ ustar x + (1 / 2 : ℝ) * inner ℝ ustar k = (3 / 2 : ℝ) * Mstar := by
    have := congrArg (inner ℝ ustar) hxeq
    dsimp only at this
    rw [inner_add_right, real_inner_smul_right, hinner_mid] at this
    exact this
  have hux : inner ℝ ustar x = Mstar := by
    linarith [hustar_K_le x hxK, hustar_K_le k hkK]
  have huk : inner ℝ ustar k = Mstar := by
    linarith [hustar_K_le x hxK, hustar_K_le k hkK]
  have hx_ne0 : x ≠ 0 := by
    intro hx0
    rw [hx0, inner_zero_right] at hux
    linarith
  have hxX : x ∈ X := (Finset.mem_insert.mp hxP).resolve_left hx_ne0
  obtain ⟨ax, bx, hax0, hbx0, habx, hxeq_seg⟩ := hustar_K_eq_seg x hxK hux
  obtain ⟨ak, bk, hak0, hbk0, habk, hkeq_seg⟩ := hustar_K_eq_seg k hkK huk
  have hcoef : bx + (1 / 2 : ℝ) * bk = 3 / 4 := by
    have hlin : (bx + (1 / 2 : ℝ) * bk - 3 / 4) • (e₁ - e₀) = 0 := by
      have h1 : x = e₀ + bx • (e₁ - e₀) := by
        have : ax = 1 - bx := by linarith
        rw [← hxeq_seg, this, sub_smul, one_smul, smul_sub]; abel
      have h2 : k = e₀ + bk • (e₁ - e₀) := by
        have : ak = 1 - bk := by linarith
        rw [← hkeq_seg, this, sub_smul, one_smul, smul_sub]; abel
      have h3 : (3 / 2 : ℝ) • mid = (3 / 2 : ℝ) • e₀ + (3 / 4 : ℝ) • (e₁ - e₀) := by
        dsimp only [mid]
        rw [smul_add, smul_smul, smul_smul, smul_sub]
        have h34 : (3 / 2 : ℝ) * (1 / 2 : ℝ) = 3 / 4 := by norm_num
        rw [h34]
        have heq0 : (3 / 2 : ℝ) • e₀ - (3 / 4 : ℝ) • e₀ = (3 / 4 : ℝ) • e₀ := by
          rw [← sub_smul]; norm_num
        calc (3 / 4 : ℝ) • e₀ + (3 / 4 : ℝ) • e₁
            = ((3 / 2 : ℝ) • e₀ - (3 / 4 : ℝ) • e₀) + (3 / 4 : ℝ) • e₁ := by rw [heq0]
          _ = (3 / 2 : ℝ) • e₀ + ((3 / 4 : ℝ) • e₁ - (3 / 4 : ℝ) • e₀) := by abel
      have h4 : x + (1 / 2 : ℝ) • k = (3 / 2 : ℝ) • e₀ + (bx + (1 / 2 : ℝ) * bk) • (e₁ - e₀) := by
        rw [h1, h2, smul_add, smul_smul, add_smul]
        have heq1 : e₀ + (1 / 2 : ℝ) • e₀ = (3 / 2 : ℝ) • e₀ := by
          calc e₀ + (1 / 2 : ℝ) • e₀ = (1 : ℝ) • e₀ + (1 / 2 : ℝ) • e₀ := by rw [one_smul]
            _ = (1 + 1 / 2 : ℝ) • e₀ := (add_smul _ _ _).symm
            _ = (3 / 2 : ℝ) • e₀ := by norm_num
        calc e₀ + bx • (e₁ - e₀) + ((1 / 2 : ℝ) • e₀ + ((1 / 2 : ℝ) * bk) • (e₁ - e₀))
            = (e₀ + (1 / 2 : ℝ) • e₀) + (bx • (e₁ - e₀) + ((1 / 2 : ℝ) * bk) • (e₁ - e₀)) := by abel
          _ = (3 / 2 : ℝ) • e₀ + (bx • (e₁ - e₀) + ((1 / 2 : ℝ) * bk) • (e₁ - e₀)) := by rw [heq1]
      have h5 : (3 / 2 : ℝ) • e₀ + (bx + (1 / 2 : ℝ) * bk) • (e₁ - e₀) =
          (3 / 2 : ℝ) • e₀ + (3 / 4 : ℝ) • (e₁ - e₀) := by
        rw [← h4, ← h3]; exact hxeq
      have h6 := add_left_cancel h5
      rw [sub_smul, h6, sub_self]
    have hsc := (smul_eq_zero.mp hlin).resolve_right (sub_ne_zero.mpr he₁_ne0)
    linarith
  have hbx_pos : 0 < bx := by linarith
  have hax_pos : 0 < ax := by linarith
  have hx_not_E : x ∉ E := by
    intro hxE
    obtain ⟨_, ux, hux_exp⟩ := hE_exp x hxE
    have hxe0 : e₀ ≠ x := by
      intro h
      have : bx • (e₁ - e₀) = 0 := by
        have h1 : x = e₀ + bx • (e₁ - e₀) := by
          have : ax = 1 - bx := by linarith
          rw [← hxeq_seg, this, sub_smul, one_smul, smul_sub]; abel
        rw [← h] at h1
        have := congrArg (fun z ↦ z - e₀) h1
        simpa using this.symm
      exact hbx_pos.ne' ((smul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr he₁_ne0))
    have hxe1 : e₁ ≠ x := by
      intro h
      have : ax • (e₀ - e₁) = 0 := by
        have h1 : x = e₁ + ax • (e₀ - e₁) := by
          have : bx = 1 - ax := by linarith
          rw [← hxeq_seg, this, sub_smul, one_smul, smul_sub]; abel
        rw [← h] at h1
        have := congrArg (fun z ↦ z - e₁) h1
        simpa using this.symm
      exact hax_pos.ne' ((smul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr he₁_ne0.symm))
    have hlt0 : inner ℝ ux e₀ < inner ℝ ux x := hux_exp e₀ he₀K hxe0
    have hlt1 : inner ℝ ux e₁ < inner ℝ ux x := hux_exp e₁ he₁K hxe1
    have hsum : inner ℝ ux x = ax * inner ℝ ux e₀ + bx * inner ℝ ux e₁ := by
      rw [← hxeq_seg, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have h1 : ax * inner ℝ ux e₀ < ax * inner ℝ ux x := mul_lt_mul_of_pos_left hlt0 hax_pos
    have h2 : bx * inner ℝ ux e₁ < bx * inner ℝ ux x := mul_lt_mul_of_pos_left hlt1 hbx_pos
    have h3 : (ax + bx) * inner ℝ ux x = inner ℝ ux x := by rw [habx, one_mul]
    linarith
  exact ⟨x, hxX, hx_not_E⟩

/-- For any convex body `K = convexHull ℝ E` with `0 ∈ interior K`, `E = -E`, and `0 ∉ E`,
the `E.card / 2` opposite pairs in `E` illuminate `∂K`. -/
lemma oppositePairIlluminates_of_convexHull {n : ℕ} {K : Set (Rn n)} (hK : IsConvexBody K)
    (h0 : (0 : Rn n) ∈ interior K) {E : Finset (Rn n)}
    (hK_hull : K = convexHull ℝ (E : Set (Rn n)))
    (hE_symm : ∀ e ∈ E, -e ∈ E) (h0E : (0 : Rn n) ∉ E) :
    ∃ m : ℕ, 2 * m = E.card ∧ OppositePairIlluminates K m := by
  classical
  obtain ⟨m, u, hm, hu_mem, hu_cov⟩ := symm_finset_even_and_pairs E hE_symm h0E
  refine ⟨m, hm, ?_⟩
  apply opposite_pair_illuminates_of_nonzero (u := u)
  · intro i hi
    exact h0E (hi ▸ hu_mem i)
  · intro x hx
    have hxK : x ∈ K := (convexBody_frontier_eq hK ▸ hx).1
    rw [hK_hull, Finset.convexHull_eq] at hxK
    obtain ⟨c, hc0, hcsum, hcx⟩ := hxK
    rw [E.centerMass_eq_of_sum_1 id hcsum] at hcx
    simp only [id_eq] at hcx
    have hex_pos : ∃ e ∈ E, 0 < c e := by
      by_contra h
      push Not at h
      have hzero : ∑ e ∈ E, c e = 0 :=
        Finset.sum_eq_zero fun e he ↦ le_antisymm (h e he) (hc0 e he)
      linarith
    obtain ⟨e, heE, hce_pos⟩ := hex_pos
    have hce_le1 : c e ≤ 1 := by
      have h1 : c e ≤ ∑ e' ∈ E, c e' :=
        Finset.single_le_sum (fun e' he' ↦ hc0 e' he') heE
      linarith
    have hne_illuminates : ∃ t : ℝ, 0 < t ∧ x + t • (-e) ∈ interior K := by
      by_cases hce1 : c e = 1
      · have hc_rest : ∀ e' ∈ E, e' ≠ e → c e' = 0 := by
          intro e' he' hne
          have hsum_er : ∑ a ∈ E.erase e, c a = 0 := by
            have := Finset.add_sum_erase E c heE
            linarith
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun a ha ↦ hc0 a (Finset.mem_of_mem_erase ha))).mp
            hsum_er e' (Finset.mem_erase.mpr ⟨hne, he'⟩)
        have hxe : x = e := by
          rw [← hcx, Finset.sum_eq_single e]
          · rw [hce1, one_smul]
          · intro e' he' hne; rw [hc_rest e' he' hne, zero_smul]
          · intro h; exact absurd heE h
        refine ⟨1 / 2, by norm_num, ?_⟩
        have heK : e ∈ K := by
          rw [hK_hull]; exact subset_convexHull ℝ (E : Set (Rn n)) heE
        have heq : x + (1 / 2 : ℝ) • (-e) = (1 - (1 / 2 : ℝ)) • e + (1 / 2 : ℝ) • (0 : Rn n) := by
          rw [hxe, smul_neg, smul_zero, add_zero, sub_smul, one_smul]; abel
        rw [heq]
        exact convex_interior_segment_of_mem hK.convex h0 heK (by norm_num) (by norm_num)
      · have hce_lt1 : c e < 1 := lt_of_le_of_ne hce_le1 hce1
        have h1m_pos : 0 < 1 - c e := sub_pos.mpr hce_lt1
        have hsum_er : ∑ a ∈ E.erase e, c a = 1 - c e := by
          have := Finset.add_sum_erase E c heE
          linarith
        let w : Rn n := (1 - c e)⁻¹ • ∑ a ∈ E.erase e, c a • a
        have hwK : w ∈ K := by
          rw [hK_hull, Finset.convexHull_eq]
          refine ⟨fun a ↦ if a = e then 0 else (1 - c e)⁻¹ * c a, ?_, ?_, ?_⟩
          · intro a ha
            dsimp only
            split_ifs
            · exact le_rfl
            · exact mul_nonneg (inv_nonneg.mpr h1m_pos.le) (hc0 a ha)
          · rw [← Finset.add_sum_erase _ _ heE]
            simp only [ite_true, zero_add]
            have heq_sum : ∑ a ∈ E.erase e, (if a = e then (0 : ℝ) else (1 - c e)⁻¹ * c a) =
                (1 - c e)⁻¹ * ∑ a ∈ E.erase e, c a := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a ha ↦ ?_
              simp [Finset.ne_of_mem_erase ha]
            rw [heq_sum, hsum_er, inv_mul_cancel₀ h1m_pos.ne']
          · rw [Finset.centerMass_eq_of_sum_1]
            · rw [← Finset.add_sum_erase _ _ heE]
              simp only [ite_true, zero_smul, zero_add]
              dsimp only [w]
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun a ha ↦ ?_
              simp [Finset.ne_of_mem_erase ha, mul_smul]
            · rw [← Finset.add_sum_erase _ _ heE]
              simp only [ite_true, zero_add]
              have heq_sum : ∑ a ∈ E.erase e, (if a = e then (0 : ℝ) else (1 - c e)⁻¹ * c a) =
                  (1 - c e)⁻¹ * ∑ a ∈ E.erase e, c a := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun a ha ↦ ?_
                simp [Finset.ne_of_mem_erase ha]
              rw [heq_sum, hsum_er, inv_mul_cancel₀ h1m_pos.ne']
        refine ⟨c e, hce_pos, ?_⟩
        have heq : x + c e • (-e) = (1 - c e) • w + c e • (0 : Rn n) := by
          have hx_split : x = c e • e + ∑ a ∈ E.erase e, c a • a := by
            rw [← hcx, ← Finset.add_sum_erase _ _ heE]
          have h1mw : (1 - c e) • w = ∑ a ∈ E.erase e, c a • a := by
            dsimp only [w]
            rw [smul_smul, mul_inv_cancel₀ h1m_pos.ne', one_smul]
          rw [hx_split, h1mw, smul_neg, smul_zero, add_zero]
          abel
        rw [heq]
        exact convex_interior_segment_of_mem hK.convex h0 hwK hce_pos hce_le1
    obtain ⟨t, ht, hxt⟩ := hne_illuminates
    obtain ⟨i, hi⟩ := hu_cov e heE
    refine ⟨i, t, ht, ?_⟩
    rcases hi with rfl | rfl
    · exact Or.inr hxt
    · exact Or.inl (by simpa using hxt)

/-- **Theorem 1 (Symmetric Kissing-Parity Bound, all `n ≥ 2`)**:
Every centrally symmetric convex body `K = -K ⊂ ℝⁿ` satisfies `c(K) ≤ c_±(K) ≤ 3^n - 3`. -/
theorem symm_kissing_parity {n : ℕ} (hn : 2 ≤ n) {K : Set (Rn n)}
    (hK : IsConvexBody K) (hK_symm : IsSymm K) :
    OppositePairIlluminates K ((3 ^ n - 3) / 2) ∧ CoveredByHomothets K (3 ^ n - 3) := by
  classical
  have h0 : (0 : Rn n) ∈ interior K := zero_mem_interior_of_symm hK hK_symm
  have hAdm0 : IsAdmSymmPacking K ∅ := by
    refine ⟨fun x hx ↦ by simp at hx, fun x hx ↦ by simp at hx, fun x hx ↦ by simp at hx⟩
  obtain ⟨X, hX, hXmax⟩ := exists_max_card_finset (IsAdmSymmPacking K) hAdm0 (3 ^ n - 1)
    (fun Y hY ↦ card_le_three_pow_sub_one hK hK_symm hY)
  have h0_notX : (0 : Rn n) ∉ X := fun h ↦ (convexBody_frontier_eq hK ▸ hX.1 0 h).2 h0
  have hfr_ne : (frontier K).Nonempty := by
    let e : Rn n := EuclideanSpace.single ⟨0, by omega⟩ 1
    have he_ne : e ≠ 0 := by
      intro h; have := congrArg (fun v : Rn n ↦ v ⟨0, by omega⟩) h; simp [e] at this
    have hge : 0 < gauge K e := gauge_pos_of_ne_zero hK h0 he_ne
    refine ⟨(gauge K e)⁻¹ • e, ?_⟩
    rw [← gauge_eq_one_iff hK h0, gauge_smul_of_nonneg (inv_nonneg.mpr hge.le), smul_eq_mul,
      inv_mul_cancel₀ hge.ne']
  have hX_ne : X.Nonempty := by
    obtain ⟨z, hz⟩ := hfr_ne
    have hnz : -z ∈ frontier K := neg_mem_frontier_of_symm hK hK_symm hz
    have hznz : z ≠ -z := by
      intro h
      have hgz : gauge K z = 1 := (gauge_eq_one_iff hK h0 z).mpr hz
      have hz0 : z = 0 := by
        have h2 : (2 : ℝ) • z = 0 := by
          rw [two_smul]
          calc z + z = z + -z := by conv_rhs => rw [← h]
            _ = 0 := add_neg_cancel z
        exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
      rw [hz0, gauge_zero] at hgz
      norm_num at hgz
    let Y : Finset (Rn n) := {z, -z}
    have hYadm : IsAdmSymmPacking K Y := by
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · intro x hx
        simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl (neg_neg z)
      · intro x hx y hy hxy
        simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hx hy
        have hgz : gauge K z = 1 := (gauge_eq_one_iff hK h0 z).mpr hz
        rcases hx with hx1 | hx1 <;> rcases hy with hy1 | hy1
        · exact absurd (hx1.trans hy1.symm) hxy
        · rw [hx1, hy1]
          have heq : z - -z = (2 : ℝ) • z := by rw [two_smul]; abel
          rw [heq, gauge_smul_of_nonneg (by norm_num), smul_eq_mul, hgz]; norm_num
        · rw [hx1, hy1]
          have heq : -z - z = -((2 : ℝ) • z) := by rw [two_smul]; abel
          rw [heq, gauge_neg_of_symm hK_symm, gauge_smul_of_nonneg (by norm_num), smul_eq_mul, hgz]
          norm_num
        · exact absurd (hx1.trans hy1.symm) hxy
    have hYcard : 2 ≤ X.card := by
      have := hXmax Y hYadm
      rw [Finset.card_pair hznz] at this
      exact this
    exact Finset.card_pos.mp (by omega)
  have hopp : OppositePairIlluminates K ((3 ^ n - 3) / 2) := by
    have hle_max : X.card ≤ 3 ^ n - 1 := card_le_three_pow_sub_one hK hK_symm hX
    by_cases hlt : X.card < 3 ^ n - 1
    · obtain ⟨m, u, hm, hu_mem, hu_cov⟩ := symm_finset_even_and_pairs X hX.2.1 h0_notX
      have hm_pos : 0 < m := by
        have := Finset.card_pos.mpr hX_ne
        omega
      have hm_le : m ≤ (3 ^ n - 3) / 2 := by
        have hodd := three_pow_odd n
        have hge := three_pow_ge_nine hn
        omega
      apply oppositePairIlluminates_mono hm_pos hm_le
      apply opposite_pair_illuminates_of_nonzero (u := u)
      · intro i hi; exact h0_notX (hi ▸ hu_mem i)
      · intro x hx
        have hex : ∃ y ∈ X, gauge K (x - y) < 1 := by
          by_contra hall
          push Not at hall
          have hgx : gauge K x = 1 := (gauge_eq_one_iff hK h0 x).mpr hx
          have hx_notX : x ∉ X := fun hxX ↦ by
            have := hall x hxX
            rw [sub_self, gauge_zero] at this
            linarith
          have hnx_notX : -x ∉ X := fun hnxX ↦ hx_notX (by simpa using hX.2.1 (-x) hnxX)
          have hx_ne_nx : x ≠ -x := by
            intro h
            have h2 : (2 : ℝ) • x = 0 := by
              rw [two_smul]
              calc x + x = x + -x := by conv_rhs => rw [← h]
                _ = 0 := add_neg_cancel x
            have hx0 : x = 0 := (smul_eq_zero.mp h2).resolve_left (by norm_num)
            rw [hx0, gauge_zero] at hgx; norm_num at hgx
          let Y : Finset (Rn n) := insert x (insert (-x) X)
          have hYadm : IsAdmSymmPacking K Y := by
            refine ⟨?_, ?_, ?_⟩
            · intro z hz
              simp only [Y, Finset.mem_insert] at hz
              rcases hz with rfl | rfl | hzX
              · exact hx
              · exact neg_mem_frontier_of_symm hK hK_symm hx
              · exact hX.1 z hzX
            · intro z hz
              simp only [Y, Finset.mem_insert] at hz ⊢
              rcases hz with rfl | rfl | hzX
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl (neg_neg x)
              · exact Or.inr (Or.inr (hX.2.1 z hzX))
            · intro a ha b hb hab
              simp only [Y, Finset.mem_insert] at ha hb
              rcases ha with ha1 | ha1 | haX <;> rcases hb with hb1 | hb1 | hbX
              · exact absurd (ha1.trans hb1.symm) hab
              · rw [ha1, hb1]
                have heq : x - -x = (2 : ℝ) • x := by rw [two_smul]; abel
                rw [heq, gauge_smul_of_nonneg (by norm_num), smul_eq_mul, hgx]; norm_num
              · rw [ha1]; exact hall b hbX
              · rw [ha1, hb1]
                have heq : -x - x = -((2 : ℝ) • x) := by rw [two_smul]; abel
                rw [heq, gauge_neg_of_symm hK_symm, gauge_smul_of_nonneg (by norm_num),
                  smul_eq_mul, hgx]; norm_num
              · exact absurd (ha1.trans hb1.symm) hab
              · rw [ha1]
                have heq : -x - b = -(x - -b) := by abel
                rw [heq, gauge_neg_of_symm hK_symm]
                exact hall (-b) (hX.2.1 b hbX)
              · rw [hb1]
                have heq : a - x = -(x - a) := by abel
                rw [heq, gauge_neg_of_symm hK_symm]
                exact hall a haX
              · rw [hb1]
                have heq : a - -x = x - -a := by abel
                rw [heq]
                exact hall (-a) (hX.2.1 a haX)
              · exact hX.2.2 a haX b hbX hab
          have hYcard : Y.card = X.card + 2 := by
            have hx_not1 : x ∉ insert (-x) X := by
              simp only [Finset.mem_insert, not_or]; exact ⟨hx_ne_nx, hx_notX⟩
            rw [Finset.card_insert_of_notMem hx_not1, Finset.card_insert_of_notMem hnx_notX]
          have hle := hXmax Y hYadm
          omega
        obtain ⟨y, hyX, hgy⟩ := hex
        have hy_ne0 : y ≠ 0 := fun h ↦ h0_notX (h ▸ hyX)
        have hxK : x ∈ K := (convexBody_frontier_eq hK ▸ hx).1
        have hxy_int : x - y ∈ interior K := (gauge_lt_one_iff hK h0 _).mp hgy
        obtain ⟨_, t, ht, hxt⟩ := illuminates_of_sub_mem_interior hK hxK hy_ne0 hxy_int
        obtain ⟨i, hi⟩ := hu_cov y hyX
        refine ⟨i, t, ht, ?_⟩
        rcases hi with rfl | rfl
        · exact Or.inr hxt
        · exact Or.inl (by simpa using hxt)
    · have hcard_eq : X.card = 3 ^ n - 1 := le_antisymm hle_max (not_lt.mp hlt)
      have htile := tiling_of_card_eq hK hK_symm hX hcard_eq
      let E : Finset (Rn n) := X.filter fun e ↦ IsExposedPoint K e
      have hEX : E ⊆ X := Finset.filter_subset _ _
      have hE_exp : ∀ e ∈ E, IsExposedPoint K e := fun e he ↦ (Finset.mem_filter.mp he).2
      have hEK : (E : Set (Rn n)) ⊆ K := fun e he ↦ (hE_exp e he).1
      have hK_hull : K = convexHull ℝ (E : Set (Rn n)) := by
        refine eq_convexHull_of_exposed_subset hK hEK fun e he ↦ ?_
        exact Finset.mem_filter.mpr ⟨exposed_mem_of_tiling (by omega) hK hK_symm hX htile he, he⟩
      have hE_symm : ∀ e ∈ E, -e ∈ E := by
        intro e he
        obtain ⟨heK, u, hu⟩ := hE_exp e he
        have hne_exp : IsExposedPoint K (-e) := by
          refine ⟨hK_symm e heK, -u, fun z hz hzne ↦ ?_⟩
          have hnzK : -z ∈ K := hK_symm z hz
          have hnz_ne : -z ≠ e := fun h ↦ hzne (by simpa using congrArg Neg.neg h)
          have hlt := hu (-z) hnzK hnz_ne
          rw [inner_neg_right] at hlt
          rw [inner_neg_left, inner_neg_left, inner_neg_right]
          linarith
        exact Finset.mem_filter.mpr ⟨exposed_mem_of_tiling (by omega) hK hK_symm hX htile hne_exp,
          hne_exp⟩
      have h0E : (0 : Rn n) ∉ E := fun h ↦ h0_notX (hEX h)
      obtain ⟨x_non, hx_nonX, hx_nonE⟩ :=
        exists_non_exposed_of_tiling hn hK hK_symm hX htile hEX hE_exp hK_hull
      have hE_lt : E.card < X.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨hEX, fun heq ↦ hx_nonE (heq ▸ hx_nonX)⟩)
      obtain ⟨mE, hmE_card, hmE_ill⟩ :=
        oppositePairIlluminates_of_convexHull hK h0 hK_hull hE_symm h0E
      have hE_ne : E.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        rw [h, Finset.coe_empty, convexHull_empty] at hK_hull
        obtain ⟨p, hp⟩ := hK.nonempty
        rw [hK_hull] at hp
        exact hp
      have hmE_pos : 0 < mE := by
        have := Finset.card_pos.mpr hE_ne
        omega
      have hmE_le : mE ≤ (3 ^ n - 3) / 2 := by
        have hodd := three_pow_odd n
        have hge := three_pow_ge_nine hn
        omega
      exact oppositePairIlluminates_mono hmE_pos hmE_le hmE_ill
  refine ⟨hopp, ?_⟩
  have hunit : UnitIlluminates K (2 * ((3 ^ n - 3) / 2)) := unitIlluminates_of_oppositePair hopp
  rw [two_mul_half_three_pow_sub_three hn] at hunit
  have hpos : 0 < 3 ^ n - 3 := by
    have := three_pow_ge_nine hn
    omega
  exact coveredByHomothets_of_unitIlluminates hK hpos hunit

end

end Theorem1

end HadwigerHighDim

