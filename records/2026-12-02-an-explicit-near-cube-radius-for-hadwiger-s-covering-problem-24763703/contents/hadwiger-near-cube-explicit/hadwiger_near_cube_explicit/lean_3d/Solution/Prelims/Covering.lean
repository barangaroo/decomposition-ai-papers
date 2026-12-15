import Solution.Prelims.Gauge

open Set Metric Filter
open scoped Topology

namespace Hadwiger3D

noncomputable section

/-! ### Equivalence of illumination and covering (Proposition 2.14) -/

/-- Helper: finite infimum of continuous real-valued functions on a nonempty finset is continuous. -/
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
      ext x
      rw [Finset.inf'_cons]
    rw [heq]
    exact hcont_a.min hcont_s

/-- Proposition 2.14 ((iv) ⇒ (iii)): If `u : Fin m → ℝ³` (`m > 0`) illuminates `∂K`, then
`K` is covered by `m` translates of `int(K)`. -/
theorem exists_interior_translate_cover_of_illuminatesBoundary
    {K : Set R3} (hK : IsConvexBody K) {m : ℕ} (hm : 0 < m) {u : Fin m → R3}
    (hillum : IlluminatesBoundary K u) :
    ∃ w : Fin m → R3, K ⊆ ⋃ i : Fin m, (fun x => x + w i) '' interior K := by
  let W : ℕ → Set R3 := fun n =>
    ⋃ i : Fin m, (fun x : R3 => x + ((1 : ℝ) / ((n : ℝ) + 1)) • u i) ⁻¹' interior K
  have hW_open : ∀ n : ℕ, IsOpen (W n) := fun n =>
    isOpen_iUnion fun i => isOpen_interior.preimage (continuous_id.add continuous_const)
  have hW_mono : ∀ {n N : ℕ}, n ≤ N → ∀ {x : R3}, x ∈ K → x ∈ W n → x ∈ W N := by
    intro n N hnN x hxK hxW
    simp only [W, mem_iUnion, mem_preimage] at hxW ⊢
    obtain ⟨i, hi⟩ := hxW
    refine ⟨i, ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    let θ : ℝ := ((n : ℝ) + 1) / ((N : ℝ) + 1)
    have hθ0 : 0 < θ := div_pos hn_pos hN_pos
    have hθ1 : θ ≤ 1 := by
      rw [div_le_one hN_pos]
      exact_mod_cast Nat.add_le_add_right hnN 1
    have hcombo : (1 - θ) • x + θ • (x + ((1 : ℝ) / ((n : ℝ) + 1)) • u i) =
        x + ((1 : ℝ) / ((N : ℝ) + 1)) • u i := by
      rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, smul_smul]
      congr 2
      dsimp only [θ]
      field_simp [hn_pos.ne', hN_pos.ne']
    rw [← hcombo]
    exact convex_interior_segment_of_mem hK.convex hi hxK hθ0 hθ1
  have hcover : K ⊆ ⋃ n : ℕ, W n := by
    intro x hxK
    rw [mem_iUnion]
    by_cases hxint : x ∈ interior K
    · let i₀ : Fin m := ⟨0, hm⟩
      obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hxint)
      obtain ⟨n, hn⟩ := exists_nat_gt (‖u i₀‖ / ρ)
      refine ⟨n, ?_⟩
      simp only [W, mem_iUnion, mem_preimage]
      refine ⟨i₀, ?_⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hdist : dist (x + ((1 : ℝ) / ((n : ℝ) + 1)) • u i₀) x < ρ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos one_pos hn_pos), one_div]
        have hlt : ‖u i₀‖ / ρ < (n : ℝ) + 1 := hn.trans (lt_add_one _)
        have hmul : ‖u i₀‖ < ((n : ℝ) + 1) * ρ := (div_lt_iff₀ hρ).mp hlt
        rw [inv_mul_lt_iff₀ hn_pos]
        linarith
      exact interior_maximal hball isOpen_ball (Metric.mem_ball.mpr hdist)
    · have hxfr : x ∈ frontier K := by
        rw [convexBody_frontier_eq hK]
        exact ⟨hxK, hxint⟩
      obtain ⟨i, _, t, ht, hxt⟩ := hillum x hxfr
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / t)
      refine ⟨n, ?_⟩
      simp only [W, mem_iUnion, mem_preimage]
      refine ⟨i, ?_⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hs_lt_t : (1 : ℝ) / ((n : ℝ) + 1) < t := by
        have h1 : 1 / t < (n : ℝ) + 1 := hn.trans (lt_add_one _)
        have h2 : 1 < ((n : ℝ) + 1) * t := (div_lt_iff₀ ht).mp h1
        rw [div_lt_iff₀ hn_pos]
        linarith
      let θ : ℝ := ((1 : ℝ) / ((n : ℝ) + 1)) / t
      have hθ0 : 0 < θ := div_pos (div_pos one_pos hn_pos) ht
      have hθ1 : θ ≤ 1 := (div_le_one ht).mpr hs_lt_t.le
      have hcombo : (1 - θ) • x + θ • (x + t • u i) =
          x + ((1 : ℝ) / ((n : ℝ) + 1)) • u i := by
        rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, smul_smul]
        congr 2
        dsimp only [θ]
        field_simp [ht.ne', hn_pos.ne']
      rw [← hcombo]
      exact convex_interior_segment_of_mem hK.convex hxt hxK hθ0 hθ1
  obtain ⟨s, hs⟩ := hK.isCompact.elim_finite_subcover W hW_open hcover
  let N : ℕ := s.sup id
  refine ⟨fun i => -(((1 : ℝ) / ((N : ℝ) + 1)) • u i), ?_⟩
  intro x hxK
  have hx_union := hs hxK
  simp only [mem_iUnion, exists_prop] at hx_union
  obtain ⟨n, hns, hxn⟩ := hx_union
  have hxN : x ∈ W N := hW_mono (Finset.le_sup (f := id) hns) hxK hxn
  simp only [W, mem_iUnion, mem_preimage] at hxN
  obtain ⟨i, hi⟩ := hxN
  rw [mem_iUnion]
  refine ⟨i, x + ((1 : ℝ) / ((N : ℝ) + 1)) • u i, hi, ?_⟩
  dsimp only
  abel

/-- Proposition 2.14 ((iii) ⇒ (ii)): If `K` is covered by `m` translates of `int(K)`, then
`K` is covered by `m` uniform smaller positive homothets `r • K + v i` with `r ∈ (0, 1)`. -/
theorem covering_of_interior_translate_cover
    {K : Set R3} (hK : IsConvexBody K) {m : ℕ} (hm : 0 < m) {w : Fin m → R3}
    (hcov : K ⊆ ⋃ i : Fin m, (fun x => x + w i) '' interior K) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ v : Fin m → R3,
      K ⊆ ⋃ i : Fin m, (fun x => r • x + v i) '' K := by
  obtain ⟨p₀, hp₀⟩ := hK.interior_nonempty
  let T : R3 ≃ₜ R3 := Homeomorph.addRight (-p₀)
  let K₀ : Set R3 := T '' K
  have hK₀ : IsConvexBody K₀ := by
    simpa [K₀, T, sub_eq_add_neg] using hK.translate (-p₀)
  have hK₀_int : interior K₀ = T '' interior K := (T.image_interior K).symm
  have h0_int : (0 : R3) ∈ interior K₀ := by
    rw [hK₀_int]
    exact ⟨p₀, hp₀, by simp [T]⟩
  have hne_fin : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let f : R3 → ℝ := fun y =>
    (Finset.univ : Finset (Fin m)).inf' hne_fin (fun i => gauge K₀ (y - w i))
  have hf_cont : Continuous f := by
    refine continuous_finset_inf' Finset.univ hne_fin _ fun i _ => ?_
    exact (convexBody_gauge_continuous hK₀ h0_int).comp (continuous_id.sub continuous_const)
  have hf_lt_one : ∀ y ∈ K₀, f y < 1 := by
    rintro y ⟨x, hxK, rfl⟩
    have hx_cov := hcov hxK
    rw [mem_iUnion] at hx_cov
    obtain ⟨i, z, hz_int, hzx⟩ := hx_cov
    have hmem : T x - w i ∈ interior K₀ := by
      rw [hK₀_int]
      refine ⟨z, hz_int, ?_⟩
      change z + -p₀ = (x + -p₀) - w i
      dsimp only at hzx
      rw [← hzx]
      abel
    have hlt : gauge K₀ (T x - w i) < 1 := (mem_interior_iff_gauge_lt_one hK₀ h0_int _).mp hmem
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
    change f (T x) = gauge K₀ (T x - w i) at hi_eq
    linarith
  have hscaled : r⁻¹ • (T x - w i) ∈ K₀ := by
    rw [mem_iff_gauge_le_one hK₀ h0_int,
      convexBody_gauge_smul_of_nonneg K₀ (inv_nonneg.mpr hr0.le)]
    calc r⁻¹ * gauge K₀ (T x - w i) ≤ r⁻¹ * r :=
          mul_le_mul_of_nonneg_left hgi (inv_nonneg.mpr hr0.le)
      _ = 1 := inv_mul_cancel₀ hr0.ne'
  obtain ⟨q, hqK, hq_eq⟩ := hscaled
  rw [mem_iUnion]
  refine ⟨i, q, hqK, ?_⟩
  have hmul : r • (q + -p₀) = (x + -p₀) - w i := by
    change r • T q = T x - w i
    rw [hq_eq, smul_inv_smul₀ hr0.ne']
  have hx_eq : x = r • q + (w i + (1 - r) • p₀) := by
    rw [smul_add, smul_neg] at hmul
    rw [sub_smul, one_smul]
    calc x = (x + -p₀ - w i) + w i + p₀ := by abel
      _ = (r • q + -(r • p₀)) + w i + p₀ := by rw [← hmul]
      _ = r • q + (w i + (p₀ - r • p₀)) := by abel
  exact hx_eq.symm

/-- Proposition 2.14: If `K` is a convex body and `u : Fin m → ℝ³` (`0 < m`) illuminates `∂K`,
then `K` can be covered by `m` uniform smaller positive homothets `r • K + v i` with `r ∈ (0, 1)`. -/
theorem covering_of_illuminatesBoundary
    {K : Set R3} (hK : IsConvexBody K) {m : ℕ} (hm : 0 < m) {u : Fin m → R3}
    (hillum : IlluminatesBoundary K u) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ v : Fin m → R3,
      K ⊆ ⋃ i : Fin m, (fun x => r • x + v i) '' K := by
  obtain ⟨w, hw⟩ := exists_interior_translate_cover_of_illuminatesBoundary hK hm hillum
  exact covering_of_interior_translate_cover hK hm hw

/-! ### Affine invariance and parallelepipeds (Lemma 2.15) -/

/-- Lemma 2.15(i) (fixed ratio): covering `(fun x => A x + b) '' K` by `m` homothets of ratio `r`
implies covering `K` by `m` homothets of the same ratio `r`. -/
theorem covering_affine_invariant_fixed_ratio
    {K : Set R3} (A : R3 ≃L[ℝ] R3) (b : R3) {m : ℕ} {r : ℝ} {v : Fin m → R3}
    (hcov : (fun x => A x + b) '' K ⊆
      ⋃ i : Fin m, (fun y => r • y + v i) '' ((fun x => A x + b) '' K)) :
    ∃ w : Fin m → R3, K ⊆ ⋃ i : Fin m, (fun x => r • x + w i) '' K := by
  refine ⟨fun i => A.symm (v i + (r - 1) • b), ?_⟩
  intro x hxK
  have hmem := hcov (mem_image_of_mem (fun z => A z + b) hxK)
  rw [mem_iUnion] at hmem
  obtain ⟨i, _, ⟨y, hyK, rfl⟩, heq⟩ := hmem
  rw [mem_iUnion]
  refine ⟨i, y, hyK, ?_⟩
  apply A.injective
  have hmap : A (r • y + A.symm (v i + (r - 1) • b)) = r • A y + v i + (r - 1) • b := by
    rw [map_add, map_smul, A.apply_symm_apply]
    abel
  have h1 : r • (A y + b) + v i = A x + b := heq
  rw [smul_add] at h1
  rw [hmap, sub_smul, one_smul]
  have h2 : A x = r • A y + r • b + v i - b := by
    calc A x = (A x + b) - b := by abel
      _ = (r • A y + r • b + v i) - b := by rw [← h1]
  rw [h2]
  abel

/-- Lemma 2.15(i): covering `(fun x => A x + b) '' K` by `m` uniform smaller homothets implies
covering `K` by `m` uniform smaller homothets. -/
theorem covering_affine_invariant
    {K : Set R3} (A : R3 ≃L[ℝ] R3) (b : R3) {m : ℕ}
    (hcov : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ v : Fin m → R3,
      (fun x => A x + b) '' K ⊆
        ⋃ i : Fin m, (fun y => r • y + v i) '' ((fun x => A x + b) '' K)) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ v : Fin m → R3,
      K ⊆ ⋃ i : Fin m, (fun x => r • x + v i) '' K := by
  obtain ⟨r, hr0, hr1, v, hcov⟩ := hcov
  obtain ⟨w, hw⟩ := covering_affine_invariant_fixed_ratio A b hcov
  exact ⟨r, hr0, hr1, w, hw⟩

/-- Forward direction of Lemma 2.15(i): covering `K` implies covering `(fun x => A x + b) '' K`. -/
theorem covering_affine_invariant_forward
    {K : Set R3} (A : R3 ≃L[ℝ] R3) (b : R3) {m : ℕ}
    (hcov : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ v : Fin m → R3,
      K ⊆ ⋃ i : Fin m, (fun x => r • x + v i) '' K) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ v : Fin m → R3,
      (fun x => A x + b) '' K ⊆
        ⋃ i : Fin m, (fun y => r • y + v i) '' ((fun x => A x + b) '' K) := by
  obtain ⟨r, hr0, hr1, v, hcov⟩ := hcov
  refine ⟨r, hr0, hr1, fun i => A (v i) + (1 - r) • b, ?_⟩
  rintro _ ⟨x, hxK, rfl⟩
  have hmem := hcov hxK
  rw [mem_iUnion] at hmem
  obtain ⟨i, y, hyK, rfl⟩ := hmem
  rw [mem_iUnion]
  refine ⟨i, A y + b, mem_image_of_mem _ hyK, ?_⟩
  dsimp only
  rw [smul_add, map_add, map_smul, sub_smul, one_smul]
  abel

/-- The standard unit cube `[-1, 1]³` is covered by `8` homothets of ratio `2 / 3`. -/
theorem unitCube_covered_by_eight :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ v : Fin 8 → R3,
      unitCube ⊆ ⋃ i : Fin 8, (fun x => r • x + v i) '' unitCube := by
  let signBit : Fin 8 → Fin 3 → ℝ := fun k j =>
    if (k.val / 2 ^ j.val) % 2 = 0 then -1 else 1
  let v : Fin 8 → R3 := fun k =>
    (EuclideanSpace.equiv (Fin 3) ℝ).symm (fun j => (1 / 3 : ℝ) * signBit k j)
  refine ⟨2 / 3, by norm_num, by norm_num, v, ?_⟩
  intro x hx
  let b0 : ℕ := if x 0 ≤ 0 then 0 else 1
  let b1 : ℕ := if x 1 ≤ 0 then 0 else 1
  let b2 : ℕ := if x 2 ≤ 0 then 0 else 1
  have hb0 : b0 ≤ 1 := by dsimp [b0]; split_ifs <;> omega
  have hb1 : b1 ≤ 1 := by dsimp [b1]; split_ifs <;> omega
  have hb2 : b2 ≤ 1 := by dsimp [b2]; split_ifs <;> omega
  let k : Fin 8 := ⟨b0 + 2 * b1 + 4 * b2, by omega⟩
  have hsign : ∀ j : Fin 3, signBit k j = if x j ≤ 0 then -1 else 1 := by
    intro j
    fin_cases j <;>
      by_cases h0 : x 0 ≤ 0 <;> by_cases h1 : x 1 ≤ 0 <;> by_cases h2 : x 2 ≤ 0 <;>
      simp [signBit, k, b0, b1, b2, h0, h1, h2]
  let y : R3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm (fun j => (3 / 2 : ℝ) * (x j - (1 / 3 : ℝ) * signBit k j))
  have hy : y ∈ unitCube := by
    intro j
    have hxj : |x j| ≤ 1 := hx j
    rw [abs_le] at hxj
    change |(3 / 2 : ℝ) * (x j - (1 / 3 : ℝ) * signBit k j)| ≤ 1
    rw [hsign j, abs_le]
    split_ifs with hle <;> constructor <;> linarith
  rw [mem_iUnion]
  refine ⟨k, y, hy, ?_⟩
  ext j
  change (2 / 3 : ℝ) * ((3 / 2 : ℝ) * (x j - (1 / 3 : ℝ) * signBit k j)) +
    (1 / 3 : ℝ) * signBit k j = x j
  ring

/-- Lemma 2.15(ii): Every parallelepiped can be covered by 8 uniform smaller positive homothets. -/
theorem parallelepiped_covered_by_eight {K : Set R3} (hK : IsParallelepiped K) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ v : Fin 8 → R3,
      K ⊆ ⋃ i : Fin 8, (fun x => r • x + v i) '' K := by
  obtain ⟨A, b, rfl⟩ := hK
  exact covering_affine_invariant_forward A b unitCube_covered_by_eight

end

end Hadwiger3D
