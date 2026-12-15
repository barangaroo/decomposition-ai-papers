import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Convex.Topology

open Set Metric Filter
open scoped Topology Pointwise

namespace Hadwiger4D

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
  refine Finset.sum_congr rfl fun i _ ↦ ?_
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

/-- Illumination of a boundary point `x` by a nonzero direction `u`. -/
def Illuminates {n : ℕ} (K : Set (Rn n)) (u x : Rn n) : Prop :=
  u ≠ 0 ∧ ∃ t : ℝ, 0 < t ∧ x + t • u ∈ interior K

lemma convexBody_frontier_eq {n : ℕ} {K : Set (Rn n)} (hK : IsConvexBody K) :
    frontier K = K \ interior K := by
  rw [frontier, hK.isClosed.closure_eq]

lemma convex_interior_segment_of_mem {n : ℕ} {K : Set (Rn n)} (hK : Convex ℝ K)
    {p x : Rn n} (hp : p ∈ interior K) (hx : x ∈ K) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (1 - t) • x + t • p ∈ interior K := by
  by_cases ht1' : t = 1
  · subst ht1'; simpa using hp
  · have hmem : (1 - t) • x + t • p ∈
        (fun z : Rn n ↦ (1 - t) • x + t • z) '' interior K :=
      ⟨p, hp, rfl⟩
    have hopen : IsOpen ((fun z : Rn n ↦ (1 - t) • x + t • z) '' interior K) := by
      let e : Rn n ≃ₜ Rn n :=
        (Homeomorph.smulOfNeZero t ht0.ne').trans (Homeomorph.addLeft ((1 - t) • x))
      exact e.isOpenMap _ isOpen_interior
    have hsub : (fun z : Rn n ↦ (1 - t) • x + t • z) '' interior K ⊆ K := by
      rintro _ ⟨z, hz, rfl⟩
      exact hK hx (interior_subset hz) (sub_nonneg.mpr ht1) ht0.le (by ring)
    exact interior_maximal hsub hopen hmem

lemma isConvexBody_image_affine {n : ℕ} {K : Set (Rn n)} (hK : IsConvexBody K)
    (A : Rn n ≃L[ℝ] Rn n) (b : Rn n) :
    IsConvexBody ((fun x ↦ A x + b) '' K) := by
  let e : Rn n ≃ₜ Rn n := A.toHomeomorph.trans (Homeomorph.addRight b)
  have heq : (fun x ↦ A x + b) '' K = e '' K := rfl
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
    frontier ((fun z ↦ A z + b) '' K) = (fun z ↦ A z + b) '' frontier K := by
  let e : Rn n ≃ₜ Rn n := A.toHomeomorph.trans (Homeomorph.addRight b)
  exact (e.image_frontier K).symm

lemma interior_image_affine {n : ℕ} {K : Set (Rn n)} (A : Rn n ≃L[ℝ] Rn n) (b : Rn n) :
    interior ((fun z ↦ A z + b) '' K) = (fun z ↦ A z + b) '' interior K := by
  let e : Rn n ≃ₜ Rn n := A.toHomeomorph.trans (Homeomorph.addRight b)
  exact (e.image_interior K).symm

lemma zero_mem_interior_of_origin_symm {n : ℕ} {K : Set (Rn n)} (hK : IsConvexBody K)
    (hsymm : ∀ x, x ∈ K ↔ -x ∈ K) :
    (0 : Rn n) ∈ interior K := by
  obtain ⟨p, hp⟩ := hK.interior_nonempty
  let e : Rn n ≃ₜ Rn n := Homeomorph.neg (Rn n)
  have hneg_eq : e '' K = K := by
    ext y
    simp only [e, mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (hsymm x).mp hx
    · intro hy; exact ⟨-y, (hsymm y).mp hy, neg_neg y⟩
  have hnp : -p ∈ interior K := by
    have : e p ∈ e '' interior K := ⟨p, hp, rfl⟩
    rwa [e.image_interior, hneg_eq] at this
  have hmid : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • (-p) ∈ interior K :=
    hK.convex_interior hp hnp (by norm_num) (by norm_num) (by norm_num)
  have hzero : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • (-p) = 0 := by
    rw [smul_neg, add_neg_cancel]
  rwa [hzero] at hmid

lemma continuous_finset_inf' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.inf' hs (fun i ↦ f i x)) := by
  induction s using Finset.cons_induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | cons a s ha ih =>
    by_cases hs' : s.Nonempty
    · have hcont_a : Continuous (f a) := hf a (Finset.mem_cons_self a s)
      have hcont_s : Continuous (fun x ↦ s.inf' hs' (fun i ↦ f i x)) :=
        ih hs' fun i hi ↦ hf i (Finset.mem_cons.mpr (Or.inr hi))
      have heq : (fun x ↦ (s.cons a ha).inf' (Finset.cons_nonempty ha) (fun i ↦ f i x)) =
          fun x ↦ min (f a x) (s.inf' hs' (fun i ↦ f i x)) := by
        ext x; rw [Finset.inf'_cons]
      rw [heq]
      exact hcont_a.min hcont_s
    · have hse : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs'
      subst hse
      simpa using hf a (Finset.mem_cons_self a ∅)

/-- **Symmetric Boltyanski Equivalence (Proposition 1 of `PROOF.md`)**:
If an origin-symmetric convex body `K ⊂ ℝⁿ` is illuminated by `m > 0` opposite pairs
`{±d_i}`, then there exist `r ∈ (0, 1)` and `v : Fin m → ℝⁿ` such that
`K ⊆ ⋃ i, ((r • K + v i) ∪ (r • K - v i))`. -/
theorem covering_of_opposite_pairs_illumination {n m : ℕ} (hm : 0 < m)
    {K : Set (Rn n)} (hK : IsConvexBody K) (hK_symm : ∀ x, x ∈ K ↔ -x ∈ K)
    {d : Fin m → Rn n}
    (hillum : ∀ x ∈ frontier K, ∃ i : Fin m,
      (∃ t : ℝ, 0 < t ∧ x + t • d i ∈ interior K) ∨
      (∃ t : ℝ, 0 < t ∧ x + t • (-d i) ∈ interior K)) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ v : Fin m → Rn n,
      K ⊆ ⋃ i : Fin m, ((fun x ↦ r • x + v i) '' K ∪ (fun x ↦ r • x - v i) '' K) := by
  have h0_int : (0 : Rn n) ∈ interior K := zero_mem_interior_of_origin_symm hK hK_symm
  let u : Fin m × Bool → Rn n := fun p ↦ if p.2 then d p.1 else -d p.1
  -- Step A: uniform interior-translate cover `K ⊆ ⋃ p, (int K) - (1/(N+1)) • u p`.
  let W : ℕ → Set (Rn n) := fun k ↦
    ⋃ p : Fin m × Bool, (fun x : Rn n ↦ x + ((1 : ℝ) / ((k : ℝ) + 1)) • u p) ⁻¹' interior K
  have hW_open : ∀ k : ℕ, IsOpen (W k) := fun k ↦
    isOpen_iUnion fun p ↦ isOpen_interior.preimage (continuous_id.add continuous_const)
  have hW_mono : ∀ {k N : ℕ}, k ≤ N → ∀ {x : Rn n}, x ∈ K → x ∈ W k → x ∈ W N := by
    intro k N hkN x hxK hxW
    simp only [W, mem_iUnion, mem_preimage] at hxW ⊢
    obtain ⟨p, hp⟩ := hxW
    refine ⟨p, ?_⟩
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    let θ : ℝ := ((k : ℝ) + 1) / ((N : ℝ) + 1)
    have hθ0 : 0 < θ := div_pos hk_pos hN_pos
    have hθ1 : θ ≤ 1 := by
      rw [div_le_one hN_pos]; exact_mod_cast Nat.add_le_add_right hkN 1
    have hcombo : (1 - θ) • x + θ • (x + ((1 : ℝ) / ((k : ℝ) + 1)) • u p) =
        x + ((1 : ℝ) / ((N : ℝ) + 1)) • u p := by
      rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, smul_smul]
      congr 2; dsimp only [θ]; field_simp [hk_pos.ne', hN_pos.ne']
    rw [← hcombo]
    exact convex_interior_segment_of_mem hK.convex hp hxK hθ0 hθ1
  have hcover : K ⊆ ⋃ k : ℕ, W k := by
    intro x hxK
    rw [mem_iUnion]
    by_cases hxint : x ∈ interior K
    · let p₀ : Fin m × Bool := (⟨0, hm⟩, true)
      obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hxint)
      obtain ⟨k, hk⟩ := exists_nat_gt (‖u p₀‖ / ρ)
      refine ⟨k, ?_⟩
      simp only [W, mem_iUnion, mem_preimage]
      refine ⟨p₀, ?_⟩
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hdist : dist (x + ((1 : ℝ) / ((k : ℝ) + 1)) • u p₀) x < ρ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos one_pos hk_pos), one_div]
        have hlt : ‖u p₀‖ / ρ < (k : ℝ) + 1 := hk.trans (lt_add_one _)
        have hmul : ‖u p₀‖ < ((k : ℝ) + 1) * ρ := (div_lt_iff₀ hρ).mp hlt
        rw [inv_mul_lt_iff₀ hk_pos]; linarith
      exact interior_maximal hball isOpen_ball (Metric.mem_ball.mpr hdist)
    · have hxfr : x ∈ frontier K := by rw [convexBody_frontier_eq hK]; exact ⟨hxK, hxint⟩
      obtain ⟨i, ⟨t, ht, hxt⟩ | ⟨t, ht, hxt⟩⟩ := hillum x hxfr
      · obtain ⟨k, hk⟩ := exists_nat_gt (1 / t)
        refine ⟨k, ?_⟩
        simp only [W, mem_iUnion, mem_preimage]
        refine ⟨(i, true), ?_⟩
        have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hs_lt_t : (1 : ℝ) / ((k : ℝ) + 1) < t := by
          have h1 : 1 / t < (k : ℝ) + 1 := hk.trans (lt_add_one _)
          have h2 : 1 < ((k : ℝ) + 1) * t := (div_lt_iff₀ ht).mp h1
          rw [div_lt_iff₀ hk_pos]; linarith
        let θ : ℝ := ((1 : ℝ) / ((k : ℝ) + 1)) / t
        have hθ0 : 0 < θ := div_pos (div_pos one_pos hk_pos) ht
        have hθ1 : θ ≤ 1 := (div_le_one ht).mpr hs_lt_t.le
        have hcombo : (1 - θ) • x + θ • (x + t • d i) =
            x + ((1 : ℝ) / ((k : ℝ) + 1)) • u (i, true) := by
          simp only [u, ↓reduceIte, smul_add, ← add_assoc, ← add_smul, sub_add_cancel,
            one_smul, smul_smul]
          congr 2; dsimp only [θ]; field_simp [ht.ne', hk_pos.ne']
        rw [← hcombo]
        exact convex_interior_segment_of_mem hK.convex hxt hxK hθ0 hθ1
      · obtain ⟨k, hk⟩ := exists_nat_gt (1 / t)
        refine ⟨k, ?_⟩
        simp only [W, mem_iUnion, mem_preimage]
        refine ⟨(i, false), ?_⟩
        have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hs_lt_t : (1 : ℝ) / ((k : ℝ) + 1) < t := by
          have h1 : 1 / t < (k : ℝ) + 1 := hk.trans (lt_add_one _)
          have h2 : 1 < ((k : ℝ) + 1) * t := (div_lt_iff₀ ht).mp h1
          rw [div_lt_iff₀ hk_pos]; linarith
        let θ : ℝ := ((1 : ℝ) / ((k : ℝ) + 1)) / t
        have hθ0 : 0 < θ := div_pos (div_pos one_pos hk_pos) ht
        have hθ1 : θ ≤ 1 := (div_le_one ht).mpr hs_lt_t.le
        have hcombo : (1 - θ) • x + θ • (x + t • (-d i)) =
            x + ((1 : ℝ) / ((k : ℝ) + 1)) • u (i, false) := by
          simp only [u, Bool.false_eq_true, ↓reduceIte, smul_add, ← add_assoc, ← add_smul,
            sub_add_cancel, one_smul, smul_smul]
          congr 2; dsimp only [θ]; field_simp [ht.ne', hk_pos.ne']
        rw [← hcombo]
        exact convex_interior_segment_of_mem hK.convex hxt hxK hθ0 hθ1
  obtain ⟨s, hs⟩ := hK.isCompact.elim_finite_subcover W hW_open hcover
  let N : ℕ := s.sup id
  let w : Fin m × Bool → Rn n := fun p ↦ -(((1 : ℝ) / ((N : ℝ) + 1)) • u p)
  have hcov : ∀ x ∈ K, ∃ p : Fin m × Bool, x - w p ∈ interior K := by
    intro x hxK
    have hx_union := hs hxK
    simp only [mem_iUnion, exists_prop] at hx_union
    obtain ⟨k, hks, hxk⟩ := hx_union
    have hxN : x ∈ W N := hW_mono (Finset.le_sup (f := id) hks) hxK hxk
    simp only [W, mem_iUnion, mem_preimage] at hxN
    obtain ⟨p, hp⟩ := hxN
    refine ⟨p, ?_⟩
    have heq : x - w p = x + ((1 : ℝ) / ((N : ℝ) + 1)) • u p := by
      dsimp only [w]; abel
    rwa [heq]
  -- Step B: shrink by max gauge over compact `K` (centered at `0 ∈ int K`).
  have hne_fin : (Finset.univ : Finset (Fin m × Bool)).Nonempty :=
    ⟨(⟨0, hm⟩, true), Finset.mem_univ _⟩
  let f : Rn n → ℝ := fun x ↦
    (Finset.univ : Finset (Fin m × Bool)).inf' hne_fin (fun p ↦ gauge K (x - w p))
  have hf_cont : Continuous f := by
    refine continuous_finset_inf' Finset.univ hne_fin _ fun p _ ↦ ?_
    exact (continuous_gauge hK.convex (mem_interior_iff_mem_nhds.mp h0_int)).comp
      (continuous_id.sub continuous_const)
  have hf_lt_one : ∀ x ∈ K, f x < 1 := by
    intro x hxK
    obtain ⟨p, hp⟩ := hcov x hxK
    have hlt : gauge K (x - w p) < 1 :=
      (gauge_lt_one_iff_mem_interior hK.convex (mem_interior_iff_mem_nhds.mp h0_int)).mpr hp
    exact lt_of_le_of_lt
      (Finset.inf'_le (f := fun q ↦ gauge K (x - w q)) (Finset.mem_univ p)) hlt
  obtain ⟨x_max, hx_max_mem, hx_max⟩ :=
    hK.isCompact.exists_isMaxOn hK.nonempty hf_cont.continuousOn
  let r : ℝ := max (1 / 2) (f x_max)
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hr1 : r < 1 := max_lt (by norm_num) (hf_lt_one x_max hx_max_mem)
  let v : Fin m → Rn n := fun i ↦ ((1 : ℝ) / ((N : ℝ) + 1)) • d i
  refine ⟨r, hr0, hr1, v, ?_⟩
  intro x hxK
  have hfle : f x ≤ r := (hx_max hxK).trans (le_max_right _ _)
  obtain ⟨p, _, hp_eq⟩ := Finset.exists_mem_eq_inf' hne_fin (fun q ↦ gauge K (x - w q))
  have hgp : gauge K (x - w p) ≤ r := by
    change f x = gauge K (x - w p) at hp_eq; linarith
  have hscaled : r⁻¹ • (x - w p) ∈ K := by
    have hmem_cl := (gauge_le_one_iff_mem_closure hK.convex (mem_interior_iff_mem_nhds.mp h0_int)
      (x := r⁻¹ • (x - w p))).mp (by
        rw [gauge_smul_of_nonneg (inv_nonneg.mpr hr0.le), smul_eq_mul]
        calc r⁻¹ * gauge K (x - w p) ≤ r⁻¹ * r :=
              mul_le_mul_of_nonneg_left hgp (inv_nonneg.mpr hr0.le)
          _ = 1 := inv_mul_cancel₀ hr0.ne')
    rwa [hK.isClosed.closure_eq] at hmem_cl
  rw [mem_iUnion]
  refine ⟨p.1, ?_⟩
  cases hb : p.2
  · left
    refine ⟨r⁻¹ • (x - w p), hscaled, ?_⟩
    dsimp only
    rw [smul_inv_smul₀ hr0.ne']
    have hwp : w p = v p.1 := by
      simp only [w, u, v, hb, Bool.false_eq_true, ↓reduceIte, smul_neg, neg_neg]
    rw [hwp]; abel
  · right
    refine ⟨r⁻¹ • (x - w p), hscaled, ?_⟩
    dsimp only
    rw [smul_inv_smul₀ hr0.ne']
    have hwp : w p = -v p.1 := by
      simp only [w, u, v, hb, ↓reduceIte]
    rw [hwp]; abel

/-- Reduction of arbitrary-center symmetric body `K` to origin-symmetric `K₀ = K - c`. -/
lemma translate_origin_symm {n : ℕ} {K : Set (Rn n)} (hK : IsConvexBody K)
    (c : Rn n) (hK_symm : ∀ x, c + x ∈ K ↔ c - x ∈ K) :
    let K₀ : Set (Rn n) := (fun x ↦ x - c) '' K
    IsConvexBody K₀ ∧ (∀ y, y ∈ K₀ ↔ -y ∈ K₀) := by
  let K₀ : Set (Rn n) := (fun x ↦ x - c) '' K
  have hK₀_eq : K₀ = (fun x ↦ ContinuousLinearEquiv.refl ℝ (Rn n) x + (-c)) '' K := by
    ext y; simp [K₀, sub_eq_add_neg]
  have hK₀_body : IsConvexBody K₀ := by
    rw [hK₀_eq]
    exact isConvexBody_image_affine hK (ContinuousLinearEquiv.refl ℝ (Rn n)) (-c)
  have hK₀_symm : ∀ y, y ∈ K₀ ↔ -y ∈ K₀ := by
    intro y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨c - (x - c), (hK_symm (x - c)).mp (by simpa [add_sub_cancel] using hx), ?_⟩
      module
    · rintro ⟨x, hx, hxy⟩
      have hx_eq : x = c - y := by
        have := congrArg (fun z ↦ z + c) hxy
        have h1 : x - c + c = x := sub_add_cancel x c
        rw [h1] at this
        rw [this]; abel
      rw [hx_eq] at hx
      exact ⟨c + y, (hK_symm y).mpr hx, add_sub_cancel_left c y⟩
  exact ⟨hK₀_body, hK₀_symm⟩

end

end Hadwiger4D
