import Solution.SegmentFree.Slice

open Set Metric Topology MeasureTheory
open scoped ENNReal

namespace Hadwiger3D

open SegmentFreeAux

noncomputable section

section Measurability

/-- Step 1 of Theorem 4.4: `segmentFreeSet K` is measurable (in fact `Gδ`) for every convex body `K`. -/
theorem segmentFreeSet_measurable {K : Set R3} (hK : IsConvexBody K) :
    MeasurableSet (segmentFreeSet K) := by
  let B : ℕ → Set S2 := fun m =>
    {u : S2 | ∃ a ∈ frontier K, ∃ b ∈ frontier K, ∃ ℓ : ℝ,
      1 / ((m : ℝ) + 1) ≤ ℓ ∧ b - a = ℓ • u.1 ∧ segment ℝ a b ⊆ frontier K}
  have hcompl : (segmentFreeSet K)ᶜ = ⋃ m : ℕ, B m := by
    ext u
    simp only [mem_compl_iff, segmentFreeSet, mem_ofPred_eq, IsSegmentFree, not_forall,
      Classical.not_not, mem_iUnion]
    constructor
    · rintro ⟨a, ha, b, hb, hne, hseg, t, ht⟩
      have ht_ne : t ≠ 0 := by
        intro ht0
        rw [ht0, zero_smul] at ht
        exact hne (sub_eq_zero.mp ht).symm
      rcases lt_or_gt_of_ne ht_ne with ht_neg | ht_pos
      · obtain ⟨m, hm⟩ := exists_nat_gt (1 / (-t))
        refine ⟨m, b, hb, a, ha, -t, ?_, ?_, ?_⟩
        · have hpos : 0 < -t := neg_pos.mpr ht_neg
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
          have h1 : 1 / (-t) < (m : ℝ) + 1 := by linarith
          have h2 := (div_lt_iff₀ hpos).mp h1
          linarith
        · rw [neg_smul, ← ht]; abel
        · rwa [segment_symm]
      · obtain ⟨m, hm⟩ := exists_nat_gt (1 / t)
        refine ⟨m, a, ha, b, hb, t, ?_, ht, hseg⟩
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
        have h1 : 1 / t < (m : ℝ) + 1 := by linarith
        have h2 := (div_lt_iff₀ ht_pos).mp h1
        linarith
    · rintro ⟨m, a, ha, b, hb, ℓ, hℓ, hba, hseg⟩
      have hℓ_pos : 0 < ℓ := lt_of_lt_of_le (by positivity) hℓ
      have hne : a ≠ b := by
        intro heq
        subst heq
        have h0 : ℓ • u.1 = 0 := by simpa using hba.symm
        rcases smul_eq_zero.mp h0 with hℓ0 | hu0
        · exact hℓ_pos.ne' hℓ0
        · have h1 : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
          rw [hu0, norm_zero] at h1
          norm_num at h1
      exact ⟨a, ha, b, hb, hne, hseg, ℓ, hba⟩
  have hfr_comp : IsCompact (frontier K) :=
    hK.1.of_isClosed_subset isClosed_frontier (by
      rw [frontier_eq_diff_interior_of_isClosed hK.1.isClosed]; exact sdiff_subset)
  have hB_closed : ∀ m : ℕ, IsClosed (B m) := by
    intro m
    rw [← isSeqClosed_iff_isClosed]
    intro us u hus hu_tend
    choose a ha b hb ℓ hℓ hba hseg using hus
    have hpair_mem : ∀ k : ℕ, (a k, b k) ∈ frontier K ×ˢ frontier K := fun k => ⟨ha k, hb k⟩
    obtain ⟨⟨a₀, b₀⟩, ⟨ha₀, hb₀⟩, φ, hφ_mono, hφ_tend⟩ :=
      (hfr_comp.prod hfr_comp).tendsto_subseq hpair_mem
    have ha_tend : Filter.Tendsto (fun k => a (φ k)) Filter.atTop (𝓝 a₀) :=
      (continuous_fst.tendsto _).comp hφ_tend
    have hb_tend : Filter.Tendsto (fun k => b (φ k)) Filter.atTop (𝓝 b₀) :=
      (continuous_snd.tendsto _).comp hφ_tend
    have hu_sub : Filter.Tendsto (fun k => (us (φ k)).1) Filter.atTop (𝓝 u.1) :=
      (continuous_subtype_val.tendsto u).comp (hu_tend.comp hφ_mono.tendsto_atTop)
    have hℓ_eq : ∀ k, ℓ k = ‖b k - a k‖ := by
      intro k
      have hℓ0 : 0 ≤ ℓ k := le_trans (by positivity) (hℓ k)
      have hu1 : ‖(us k).1‖ = 1 := mem_sphere_zero_iff_norm.mp (us k).2
      rw [hba k, norm_smul, Real.norm_eq_abs, abs_of_nonneg hℓ0, hu1, mul_one]
    have hℓ_tend : Filter.Tendsto (fun k => ℓ (φ k)) Filter.atTop (𝓝 ‖b₀ - a₀‖) := by
      have h1 := (hb_tend.sub ha_tend).norm
      simpa [← hℓ_eq] using h1
    have hℓ₀_ge : 1 / ((m : ℝ) + 1) ≤ ‖b₀ - a₀‖ :=
      ge_of_tendsto hℓ_tend (Filter.Eventually.of_forall (fun k => hℓ (φ k)))
    have hba₀ : b₀ - a₀ = ‖b₀ - a₀‖ • u.1 := by
      have h1 : Filter.Tendsto (fun k => b (φ k) - a (φ k)) Filter.atTop (𝓝 (b₀ - a₀)) :=
        hb_tend.sub ha_tend
      have h2 : Filter.Tendsto (fun k => ℓ (φ k) • (us (φ k)).1) Filter.atTop (𝓝 (‖b₀ - a₀‖ • u.1)) :=
        hℓ_tend.smul hu_sub
      have h1' : Filter.Tendsto (fun k => ℓ (φ k) • (us (φ k)).1) Filter.atTop (𝓝 (b₀ - a₀)) := by
        simpa [← hba] using h1
      exact tendsto_nhds_unique h1' h2
    have hseg₀ : segment ℝ a₀ b₀ ⊆ frontier K := by
      rintro x ⟨s, t, hs, ht, hst, rfl⟩
      have hseq_mem : ∀ k, s • a (φ k) + t • b (φ k) ∈ frontier K := fun k =>
        hseg (φ k) ⟨s, t, hs, ht, hst, rfl⟩
      have hseq_tend : Filter.Tendsto (fun k => s • a (φ k) + t • b (φ k))
          Filter.atTop (𝓝 (s • a₀ + t • b₀)) :=
        (ha_tend.const_smul s).add (hb_tend.const_smul t)
      exact isClosed_frontier.mem_of_tendsto hseq_tend (Filter.Eventually.of_forall hseq_mem)
    exact ⟨a₀, ha₀, b₀, hb₀, ‖b₀ - a₀‖, hℓ₀_ge, hba₀, hseg₀⟩
  have hcompl_meas : MeasurableSet (segmentFreeSet K)ᶜ := by
    rw [hcompl]
    exact MeasurableSet.iUnion (fun m => (hB_closed m).measurableSet)
  exact MeasurableSet.of_compl hcompl_meas

end Measurability

section TranslationAndSymmetry

namespace SegmentFreeAux

/-- Translating a convex body preserves `segmentFreeSet`. -/
lemma segmentFreeSet_translate (K : Set R3) (p : R3) :
    segmentFreeSet ((fun x => x + p) '' K) = segmentFreeSet K := by
  let h : R3 ≃ₜ R3 := Homeomorph.addRight p
  have hfr : frontier ((fun x => x + p) '' K) = (fun x => x + p) '' frontier K := by
    simpa [h] using (h.image_frontier K).symm
  ext w
  simp only [segmentFreeSet, mem_ofPred_eq, IsSegmentFree]
  constructor
  · intro hw a ha b hb hne hseg hpar
    have ha' : a + p ∈ frontier ((fun x => x + p) '' K) := hfr ▸ ⟨a, ha, rfl⟩
    have hb' : b + p ∈ frontier ((fun x => x + p) '' K) := hfr ▸ ⟨b, hb, rfl⟩
    have hne' : a + p ≠ b + p := fun h => hne (add_right_cancel h)
    have hseg' : segment ℝ (a + p) (b + p) ⊆ frontier ((fun x => x + p) '' K) := by
      rintro y ⟨s, t, hs, ht, hst, rfl⟩
      rw [hfr]
      refine ⟨s • a + t • b, hseg ⟨s, t, hs, ht, hst, rfl⟩, ?_⟩
      rw [smul_add, smul_add]
      have hp : s • p + t • p = p := by rw [← add_smul, hst, one_smul]
      calc
        s • a + t • b + p = s • a + t • b + (s • p + t • p) := by rw [hp]
        _ = s • a + s • p + (t • b + t • p) := by abel
    have hpar' : ∃ t : ℝ, (b + p) - (a + p) = t • w.1 := by
      simpa [add_sub_add_right_eq_sub] using hpar
    exact hw (a + p) ha' (b + p) hb' hne' hseg' hpar'
  · intro hw a' ha' b' hb' hne' hseg' hpar'
    rw [hfr] at ha' hb'
    rcases ha' with ⟨a, ha, rfl⟩
    rcases hb' with ⟨b, hb, rfl⟩
    have hne : a ≠ b := fun h => hne' (congrArg (· + p) h)
    have hseg : segment ℝ a b ⊆ frontier K := by
      rintro x ⟨s, t, hs, ht, hst, rfl⟩
      have hmem : s • (a + p) + t • (b + p) ∈ frontier ((fun x => x + p) '' K) :=
        hseg' ⟨s, t, hs, ht, hst, rfl⟩
      rw [hfr] at hmem
      rcases hmem with ⟨y, hy, hy_eq⟩
      have hcalc : s • (a + p) + t • (b + p) = (s • a + t • b) + p := by
        rw [smul_add, smul_add]
        have hp : s • p + t • p = p := by rw [← add_smul, hst, one_smul]
        calc
          s • a + s • p + (t • b + t • p) = (s • a + t • b) + (s • p + t • p) := by abel
          _ = (s • a + t • b) + p := by rw [hp]
      rw [hcalc] at hy_eq
      rwa [← add_right_cancel hy_eq]
    have hpar : ∃ t : ℝ, b - a = t • w.1 := by
      simpa [add_sub_add_right_eq_sub] using hpar'
    exact hw a ha b hb hne hseg hpar

/-- Translating a convex body yields a convex body, and shifts interior points accordingly. -/
lemma isConvexBody_translate {K : Set R3} (hK : IsConvexBody K) (p : R3) :
    IsConvexBody ((fun x => x + p) '' K) := by
  let h : R3 ≃ₜ R3 := Homeomorph.addRight p
  refine ⟨hK.1.image h.continuous, by simpa [add_comm] using hK.2.1.translate p, ?_⟩
  rcases hK.2.2 with ⟨x₀, hx₀⟩
  refine ⟨x₀ + p, ?_⟩
  have hint : interior ((fun x => x + p) '' K) = (fun x => x + p) '' interior K := by
    simpa [h] using (h.image_interior K).symm
  rw [hint]
  exact ⟨x₀, hx₀, rfl⟩

/-- Coordinate-swap linear isometry equivalence on `ℝ³` swapping index `j` and index `2`. -/
def coordSwap (j : Fin 3) : R3 ≃ₗᵢ[ℝ] R3 where
  toFun x := WithLp.toLp 2 (fun i => x (Equiv.swap j 2 i))
  invFun x := WithLp.toLp 2 (fun i => x (Equiv.swap j 2 i))
  map_add' x y := by ext i; rfl
  map_smul' c x := by ext i; rfl
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp
  norm_map' x := by
    change ‖WithLp.toLp 2 (fun i => x (Equiv.swap j 2 i))‖ = ‖x‖
    have hsq : ‖WithLp.toLp 2 (fun i => x (Equiv.swap j 2 i))‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      exact Equiv.sum_comp (Equiv.swap j 2) (fun i => ‖x i‖ ^ 2)
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun i => x (Equiv.swap j 2 i))), norm_nonneg x]

lemma coordSwap_apply (j : Fin 3) (x : R3) (i : Fin 3) :
    coordSwap j x i = x (Equiv.swap j 2 i) := rfl

lemma coordSwap_involutive (j : Fin 3) (x : R3) :
    coordSwap j (coordSwap j x) = x := by
  ext i
  simp [coordSwap_apply]

lemma isConvexBody_image_isometry {K : Set R3} (hK : IsConvexBody K) (Q : R3 ≃ₗᵢ[ℝ] R3) :
    IsConvexBody (Q '' K) := by
  refine ⟨hK.1.image Q.continuous, hK.2.1.linear_image Q.toLinearMap, ?_⟩
  rcases hK.2.2 with ⟨x₀, hx₀⟩
  refine ⟨Q x₀, ?_⟩
  have hint : interior (Q '' K) = Q '' interior K := by
    simpa using (Q.toHomeomorph.image_interior K).symm
  rw [hint]
  exact ⟨x₀, hx₀, rfl⟩

end SegmentFreeAux

end TranslationAndSymmetry

section Theorem44

/-- Step 2 of Theorem 4.4: If `u ∉ E_flat` is witnessed by `[a, b] ⊆ ∂K` and `c ∈ (a, b)`,
    then `c` does not admit two linearly independent symmetric directions in `K`. -/
lemma SegmentFreeAux.no_two_indep_symm_dirs_of_not_flat {K : Set R3} (hK : IsConvexBody K)
    {u : S2} (hu_not_flat : u ∉ flatFaceGreatCircles K)
    {a b c : R3} (ha : a ∈ frontier K) (hb : b ∈ frontier K) (hne : a ≠ b)
    (hseg : segment ℝ a b ⊆ frontier K) {t : ℝ} (hpar : b - a = t • u.1)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (hc_eq : c = (1 - lam) • a + lam • b) :
    NoTwoIndepSymmDirs K c := by
  intro w₁ w₂ hli hp₁ hm₁ hp₂ hm₂
  have hc_fr : c ∈ frontier K := hseg ⟨1 - lam, lam, by linarith, hlam0.le, by ring, hc_eq.symm⟩
  have hc_K : c ∈ K := by
    rw [frontier_eq_diff_interior_of_isClosed hK.1.isClosed] at hc_fr
    exact hc_fr.1
  obtain ⟨n, hn_max⟩ := exists_supporting_normal_of_frontier hK hc_fr
  have hsup : supportFn K n.1 = inner ℝ n.1 c := supportFn_eq_of_max hc_K hn_max
  have hw₁_orth : inner ℝ n.1 w₁ = 0 := by
    have h1 := hn_max (c + w₁) hp₁
    have h2 := hn_max (c - w₁) hm₁
    rw [inner_add_right] at h1
    rw [inner_sub_right] at h2
    linarith
  have hw₂_orth : inner ℝ n.1 w₂ = 0 := by
    have h1 := hn_max (c + w₂) hp₂
    have h2 := hn_max (c - w₂) hm₂
    rw [inner_add_right] at h1
    rw [inner_sub_right] at h2
    linarith
  have hc_face : c ∈ exposedFace K n.1 := ⟨hc_K, hsup.symm⟩
  have hp₁_face : c + w₁ ∈ exposedFace K n.1 := ⟨hp₁, by rw [inner_add_right, hw₁_orth, add_zero, hsup]⟩
  have hp₂_face : c + w₂ ∈ exposedFace K n.1 := ⟨hp₂, by rw [inner_add_right, hw₂_orth, add_zero, hsup]⟩
  have haff : AffineIndependent ℝ ![c, c + w₁, c + w₂] := by
    intro s f hf_sum hf_comb
    let g : Fin 3 → ℝ := fun i => if i ∈ s then f i else 0
    have hg_sum : ∑ i : Fin 3, g i = 0 := by
      have : ∑ i : Fin 3, g i = ∑ i ∈ s, f i := by
        rw [← Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => by simp [g, hi])]
        exact Finset.sum_congr rfl (fun i hi => by simp [g, hi])
      rw [this, hf_sum]
    have hg_comb : ∑ i : Fin 3, g i • ![c, c + w₁, c + w₂] i = 0 := by
      have h1 := Finset.weightedVSub_eq_linear_combination s (p := ![c, c + w₁, c + w₂]) hf_sum
      rw [hf_comb] at h1
      have h2 : ∑ i : Fin 3, g i • ![c, c + w₁, c + w₂] i =
          ∑ i ∈ s, f i • ![c, c + w₁, c + w₂] i := by
        rw [← Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => by simp [g, hi])]
        exact Finset.sum_congr rfl (fun i hi => by simp [g, hi])
      rw [h2, ← h1]
    rw [Fin.sum_univ_three] at hg_sum hg_comb
    change g 0 • c + g 1 • (c + w₁) + g 2 • (c + w₂) = 0 at hg_comb
    have hw_comb : g 1 • w₁ + g 2 • w₂ = 0 := by
      have hrew : g 0 • c + g 1 • (c + w₁) + g 2 • (c + w₂) =
          (g 0 + g 1 + g 2) • c + g 1 • w₁ + g 2 • w₂ := by module
      rw [hrew, hg_sum, zero_smul, zero_add] at hg_comb
      exact hg_comb
    have hli_app := Fintype.linearIndependent_iff.mp hli ![g 1, g 2] (by
      rw [Fin.sum_univ_two]; simpa using hw_comb)
    have hg1 : g 1 = 0 := hli_app 0
    have hg2 : g 2 = 0 := hli_app 1
    have hg0 : g 0 = 0 := by linarith
    intro i hi
    have hgi : g i = f i := by simp [g, hi]
    rw [← hgi]
    fin_cases i
    · exact hg0
    · exact hg1
    · exact hg2
  have hn_flat : n ∈ flatFaceNormals K := ⟨c, c + w₁, c + w₂, hc_face, hp₁_face, hp₂_face, haff⟩
  have haK : a ∈ K := by
    rw [frontier_eq_diff_interior_of_isClosed hK.1.isClosed] at ha; exact ha.1
  have hbK : b ∈ K := by
    rw [frontier_eq_diff_interior_of_isClosed hK.1.isClosed] at hb; exact hb.1
  have ha_le : inner ℝ n.1 a ≤ inner ℝ n.1 c := hn_max a haK
  have hb_le : inner ℝ n.1 b ≤ inner ℝ n.1 c := hn_max b hbK
  have hcomb_inner : inner ℝ n.1 c = (1 - lam) * inner ℝ n.1 a + lam * inner ℝ n.1 b := by
    conv_lhs => rw [hc_eq]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have ha_eq : inner ℝ n.1 a = inner ℝ n.1 c := by nlinarith
  have hb_eq : inner ℝ n.1 b = inner ℝ n.1 c := by nlinarith
  have hsub_zero : inner ℝ n.1 (b - a) = 0 := by
    rw [inner_sub_right, ha_eq, hb_eq, sub_self]
  rw [hpar, real_inner_smul_right] at hsub_zero
  have ht_ne : t ≠ 0 := by
    intro ht0
    rw [ht0, zero_smul] at hpar
    exact hne (sub_eq_zero.mp hpar).symm
  have hu_orth : inner ℝ n.1 u.1 = 0 := (mul_eq_zero.mp hsub_zero).resolve_left ht_ne
  exact hu_not_flat (mem_biUnion hn_flat hu_orth)

/-- `coordSwap j` preserves `flatFaceGreatCircles`. -/
private lemma coordSwap_not_mem_flatFaceGreatCircles {K : Set R3} (j : Fin 3) {u : S2}
    (hu : u ∉ flatFaceGreatCircles K) :
    (⟨coordSwap j u.1, mem_sphere_zero_iff_norm.mpr (by
      rw [(coordSwap j).norm_map]; exact mem_sphere_zero_iff_norm.mp u.2)⟩ : S2) ∉
      flatFaceGreatCircles (coordSwap j '' K) := by
  intro hmem
  rw [flatFaceGreatCircles, mem_iUnion₂] at hmem
  rcases hmem with ⟨n', hn'_flat, hn'_orth⟩
  rcases hn'_flat with ⟨y₀, y₁, y₂, hy₀, hy₁, hy₂, haff'⟩
  let Q := coordSwap j
  let n : S2 := ⟨Q n'.1, mem_sphere_zero_iff_norm.mpr (by
    rw [Q.norm_map]; exact mem_sphere_zero_iff_norm.mp n'.2)⟩
  have hsup_eq : supportFn (Q '' K) n'.1 = supportFn K n.1 := by
    unfold supportFn
    congr 1
    ext r
    simp only [mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨x, hx, ?_⟩
      have := Q.inner_map_map x (Q n'.1)
      simpa [Q, n, coordSwap_involutive] using this.symm
    · rintro ⟨x, hx, rfl⟩
      refine ⟨Q x, ⟨x, hx, rfl⟩, ?_⟩
      have := Q.inner_map_map x (Q n'.1)
      simpa [Q, n, coordSwap_involutive] using this
  have hpull : ∀ y ∈ exposedFace (Q '' K) n'.1, Q y ∈ exposedFace K n.1 := by
    rintro y ⟨⟨x, hxK, rfl⟩, hval⟩
    refine ⟨by simpa [Q, coordSwap_involutive] using hxK, ?_⟩
    rw [← hsup_eq, ← hval]
    have := Q.inner_map_map n'.1 (Q x)
    simpa [Q, n, coordSwap_involutive] using this
  have haff : AffineIndependent ℝ ![Q y₀, Q y₁, Q y₂] := by
    intro s f hf_sum hf_comb
    apply haff' s f hf_sum
    rw [Finset.weightedVSub_eq_linear_combination s hf_sum] at hf_comb ⊢
    apply Q.injective
    rw [map_sum, map_zero]
    rw [← hf_comb]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    fin_cases i <;> simp [map_smul]
  have hn_flat : n ∈ flatFaceNormals K :=
    ⟨Q y₀, Q y₁, Q y₂, hpull y₀ hy₀, hpull y₁ hy₁, hpull y₂ hy₂, haff⟩
  have hu_orth : inner ℝ n.1 u.1 = 0 := by
    change inner ℝ (Q n'.1) u.1 = 0
    rw [← Q.inner_map_map (Q n'.1) u.1, coordSwap_involutive]
    exact hn'_orth
  exact hu (mem_biUnion hn_flat hu_orth)

/-- Theorem 4.4 (parameterized by spherical cap bound, great circle nullity, and `O(3)` invariance):
    For every convex body `K ⊂ ℝ³`, `segmentFreeSet K` is measurable and has `σSphere`-measure `1`. -/
theorem segmentFreeSet_measurable_and_measure_one_of_hyp
    (hcap : ∀ (u₀ : S2) (δ : ℝ), 0 ≤ δ → δ ≤ 2 →
      σSphere {u : S2 | dist u.1 u₀.1 ≤ δ} ≤ ENNReal.ofReal (δ ^ 2 / 4))
    (hgc : ∀ n : R3, n ≠ 0 → σSphere {u : S2 | inner ℝ n u.1 = 0} = 0)
    (hO3 : ∀ Q : R3 ≃ₗᵢ[ℝ] R3, ∀ A : Set S2,
      σSphere ((fun u : S2 => (⟨Q u.1, mem_sphere_zero_iff_norm.mpr (by
        rw [Q.norm_map]; exact mem_sphere_zero_iff_norm.mp u.2)⟩ : S2)) ⁻¹' A) =
      σSphere A)
    {K : Set R3} (hK : IsConvexBody K) :
    MeasurableSet (segmentFreeSet K) ∧ σSphere (segmentFreeSet K) = 1 := by
  have hmeas : MeasurableSet (segmentFreeSet K) := segmentFreeSet_measurable hK
  -- Translate `K` so `0 ∈ interior K₀`
  rcases hK.2.2 with ⟨p₀, hp₀⟩
  let K₀ : Set R3 := (fun x => x + (-p₀)) '' K
  have hK₀ : IsConvexBody K₀ := isConvexBody_translate hK (-p₀)
  have h0K₀ : (0 : R3) ∈ interior K₀ := by
    let h : R3 ≃ₜ R3 := Homeomorph.addRight (-p₀)
    have hint : interior K₀ = (fun x => x + (-p₀)) '' interior K := by
      simpa [K₀, h] using (h.image_interior K).symm
    rw [hint]
    exact ⟨p₀, hp₀, add_neg_cancel p₀⟩
  have hsf_eq : segmentFreeSet K₀ = segmentFreeSet K := segmentFreeSet_translate K (-p₀)
  -- Show `σSphere (segmentFreeSet K₀)ᶜ = 0`
  let sphereSwap : Fin 3 → S2 → S2 := fun j u =>
    ⟨coordSwap j u.1, mem_sphere_zero_iff_norm.mpr (by
      rw [(coordSwap j).norm_map]; exact mem_sphere_zero_iff_norm.mp u.2)⟩
  have hcover : (segmentFreeSet K₀)ᶜ \ flatFaceGreatCircles K₀ ⊆
      ⋃ (j : Fin 3) (m : ℕ) (q : ℚ),
        (sphereSwap j) ⁻¹' sliceDirSet (coordSwap j '' K₀) m (q : ℝ) := by
    rintro u ⟨hu_not_sf, hu_not_flat⟩
    simp only [mem_compl_iff, segmentFreeSet, mem_ofPred_eq, IsSegmentFree, not_forall,
      Classical.not_not] at hu_not_sf
    rcases hu_not_sf with ⟨a, ha, b, hb, hne, hseg, t, hpar⟩
    have hex_j : ∃ j : Fin 3, a j ≠ b j := by
      by_contra hall
      push Not at hall
      exact hne (by ext i; exact hall i)
    rcases hex_j with ⟨j, hj⟩
    let Q := coordSwap j
    let K' := Q '' K₀
    have hK' : IsConvexBody K' := isConvexBody_image_isometry hK₀ Q
    have hfr' : frontier K' = Q '' frontier K₀ := (Q.toHomeomorph.image_frontier K₀).symm
    let u' : S2 := sphereSwap j u
    have hu'_not_flat : u' ∉ flatFaceGreatCircles K' :=
      coordSwap_not_mem_flatFaceGreatCircles j hu_not_flat
    -- Ensure `a' 2 < b' 2` by swapping if necessary
    obtain ⟨a', b', ha', hb', hseg', t', hpar', hlt2⟩ :
        ∃ a' b' : R3, a' ∈ frontier K' ∧ b' ∈ frontier K' ∧
          segment ℝ a' b' ⊆ frontier K' ∧
          ∃ t' : ℝ, b' - a' = t' • u'.1 ∧ a' 2 < b' 2 := by
      have hQa : Q a ∈ frontier K' := hfr' ▸ ⟨a, ha, rfl⟩
      have hQb : Q b ∈ frontier K' := hfr' ▸ ⟨b, hb, rfl⟩
      have hQseg : segment ℝ (Q a) (Q b) ⊆ frontier K' := by
        rintro y ⟨r, s, hr, hs, hrs, rfl⟩
        rw [hfr']
        refine ⟨r • a + s • b, hseg ⟨r, s, hr, hs, hrs, rfl⟩, ?_⟩
        simp [map_add, map_smul]
      have hQpar : Q b - Q a = t • u'.1 := by
        rw [← map_sub, hpar, map_smul]
      have hne2 : Q a 2 ≠ Q b 2 := by
        simpa [Q, coordSwap_apply] using hj
      rcases lt_or_gt_of_ne hne2 with hlt | hgt
      · exact ⟨Q a, Q b, hQa, hQb, hQseg, t, hQpar, hlt⟩
      · refine ⟨Q b, Q a, hQb, hQa, ?_, -t, ?_, hgt⟩
        · rwa [segment_symm]
        · rw [neg_smul, ← hQpar]; abel
    have hne' : a' ≠ b' := fun h => ne_of_lt hlt2 (congrArg (fun x : R3 => x 2) h)
    have hdiff_pos : 0 < b' 2 - a' 2 := sub_pos.mpr hlt2
    obtain ⟨m, hm⟩ := exists_nat_gt (3 / (b' 2 - a' 2))
    let step : ℝ := 1 / ((m : ℝ) + 1)
    have hstep_pos : 0 < step := by positivity
    have h3step : 3 * step < b' 2 - a' 2 := by
      have h1 : 3 / (b' 2 - a' 2) < (m : ℝ) + 1 := by linarith
      have h2 := (div_lt_iff₀ hdiff_pos).mp h1
      dsimp only [step]
      have hden : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      rw [mul_one_div, div_lt_iff₀ hden]
      linarith
    obtain ⟨q, hql, hqr⟩ := exists_rat_btwn (by linarith : a' 2 + step < b' 2 - step)
    rw [mem_iUnion]
    refine ⟨j, ?_⟩
    rw [mem_iUnion]
    refine ⟨m, ?_⟩
    rw [mem_iUnion]
    refine ⟨q, ?_⟩
    change u' ∈ sliceDirSet K' m (q : ℝ)
    let lam : ℝ := ((q : ℝ) - a' 2) / (b' 2 - a' 2)
    have hlam0 : 0 < lam := div_pos (by linarith) hdiff_pos
    have hlam1 : lam < 1 := (div_lt_one hdiff_pos).mpr (by linarith)
    let c : R3 := (1 - lam) • a' + lam • b'
    have hc_2 : c 2 = (q : ℝ) := by
      simp only [c, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, lam]
      field_simp
      ring
    let c' : R2 := proj2 c
    have hc'_eq : embed3 (q : ℝ) c' = c := by
      rw [← hc_2]; exact embed3_proj2 c
    let v : R2 := (b' 2 - a' 2)⁻¹ • (proj2 b' - proj2 a')
    have hv_embed : (b' 2 - a' 2) • embed3 1 v = b' - a' := by
      ext i
      fin_cases i
      · simp [embed3, v, proj2, mul_inv_cancel_left₀ hdiff_pos.ne']
      · simp [embed3, v, proj2, mul_inv_cancel_left₀ hdiff_pos.ne']
      · simp [embed3]
    have hc_fr : embed3 (q : ℝ) c' ∈ frontier K' := by
      rw [hc'_eq]
      exact hseg' ⟨1 - lam, lam, by linarith, hlam0.le, by ring, rfl⟩
    have hc_no2 : NoTwoIndepSymmDirs K' (embed3 (q : ℝ) c') := by
      rw [hc'_eq]
      exact no_two_indep_symm_dirs_of_not_flat hK' hu'_not_flat ha' hb' hne' hseg' hpar'
        hlam0 hlam1 rfl
    have hc_plus_K : embed3 (q : ℝ) c' + step • embed3 1 v ∈ K' := by
      let μ : ℝ := ((q : ℝ) + step - a' 2) / (b' 2 - a' 2)
      have hμ0 : 0 ≤ μ := div_nonneg (by linarith) hdiff_pos.le
      have hμ1 : μ ≤ 1 := (div_le_one hdiff_pos).mpr (by linarith)
      have heq : embed3 (q : ℝ) c' + step • embed3 1 v = (1 - μ) • a' + μ • b' := by
        rw [hc'_eq]
        have hstep_v : step • embed3 1 v = (step / (b' 2 - a' 2)) • (b' - a') := by
          rw [← hv_embed, smul_smul, div_mul_cancel₀ _ hdiff_pos.ne']
        rw [hstep_v]
        have hμ_eq : μ = lam + step / (b' 2 - a' 2) := by
          dsimp only [μ, lam]; field_simp; ring
        rw [hμ_eq]
        dsimp only [c]
        module
      rw [heq]
      have hfr_mem := hseg' ⟨1 - μ, μ, by linarith, hμ0, by ring, rfl⟩
      rw [frontier_eq_diff_interior_of_isClosed hK'.1.isClosed] at hfr_mem
      exact hfr_mem.1
    have hc_minus_K : embed3 (q : ℝ) c' - step • embed3 1 v ∈ K' := by
      let μ : ℝ := ((q : ℝ) - step - a' 2) / (b' 2 - a' 2)
      have hμ0 : 0 ≤ μ := div_nonneg (by linarith) hdiff_pos.le
      have hμ1 : μ ≤ 1 := (div_le_one hdiff_pos).mpr (by linarith)
      have heq : embed3 (q : ℝ) c' - step • embed3 1 v = (1 - μ) • a' + μ • b' := by
        rw [hc'_eq]
        have hstep_v : step • embed3 1 v = (step / (b' 2 - a' 2)) • (b' - a') := by
          rw [← hv_embed, smul_smul, div_mul_cancel₀ _ hdiff_pos.ne']
        rw [hstep_v]
        have hμ_eq : μ = lam - step / (b' 2 - a' 2) := by
          dsimp only [μ, lam]; field_simp; ring
        rw [hμ_eq]
        dsimp only [c]
        module
      rw [heq]
      have hfr_mem := hseg' ⟨1 - μ, μ, by linarith, hμ0, by ring, rfl⟩
      rw [frontier_eq_diff_interior_of_isClosed hK'.1.isClosed] at hfr_mem
      exact hfr_mem.1
    have hu'_eq : u' = slopeMap v ∨ u'.1 = -(slopeMap v).1 := by
      have heq : t' • u'.1 = (b' 2 - a' 2) • embed3 1 v := hpar'.symm.trans hv_embed.symm
      have ht'_ne : t' ≠ 0 := by
        intro h0
        rw [h0, zero_smul] at hpar'
        exact hne' (sub_eq_zero.mp hpar').symm
      have hu'_norm : ‖u'.1‖ = 1 := mem_sphere_zero_iff_norm.mp u'.2
      have hnorm_eq : |t'| = (b' 2 - a' 2) * ‖embed3 1 v‖ := by
        have := congrArg norm heq
        simp only [norm_smul, Real.norm_eq_abs, hu'_norm, mul_one, abs_of_pos hdiff_pos] at this
        exact this
      have hne_v : ‖embed3 1 v‖ ≠ 0 :=
        (lt_of_lt_of_le zero_lt_one (norm_embed3_one_ge_one v)).ne'
      rcases lt_or_gt_of_ne ht'_ne with ht'_neg | ht'_pos
      · right
        have ht'_val : t' = -((b' 2 - a' 2) * ‖embed3 1 v‖) := by
          rw [abs_of_neg ht'_neg] at hnorm_eq; linarith
        have hu1 : u'.1 = t'⁻¹ • ((b' 2 - a' 2) • embed3 1 v) := by
          rw [← heq, inv_smul_smul₀ ht'_ne]
        rw [hu1, ht'_val, smul_smul]
        have hcoef : (-((b' 2 - a' 2) * ‖embed3 1 v‖))⁻¹ * (b' 2 - a' 2) = -(‖embed3 1 v‖⁻¹) := by
          have hne_d : b' 2 - a' 2 ≠ 0 := hdiff_pos.ne'
          field_simp
        rw [hcoef, neg_smul]
        rfl
      · left
        apply Subtype.ext
        have ht'_val : t' = (b' 2 - a' 2) * ‖embed3 1 v‖ := by
          rw [abs_of_pos ht'_pos] at hnorm_eq; exact hnorm_eq
        have hu1 : u'.1 = t'⁻¹ • ((b' 2 - a' 2) • embed3 1 v) := by
          rw [← heq, inv_smul_smul₀ ht'_ne]
        rw [hu1, ht'_val, smul_smul]
        have hcoef : ((b' 2 - a' 2) * ‖embed3 1 v‖)⁻¹ * (b' 2 - a' 2) = ‖embed3 1 v‖⁻¹ := by
          have hne_d : b' 2 - a' 2 ≠ 0 := hdiff_pos.ne'
          field_simp
        rw [hcoef]
        rfl
    exact ⟨c', v, hc_fr, hc_no2, hc_plus_K, hc_minus_K, hu'_eq⟩
  have hunion_zero : σSphere (⋃ (j : Fin 3) (m : ℕ) (q : ℚ),
      (sphereSwap j) ⁻¹' sliceDirSet (coordSwap j '' K₀) m (q : ℝ)) = 0 := by
    refine measure_iUnion_null (fun j => ?_)
    refine measure_iUnion_null (fun m => ?_)
    refine measure_iUnion_null (fun q => ?_)
    rw [hO3 (coordSwap j) _]
    exact sliceDirSet_measure_zero hcap (isConvexBody_image_isometry hK₀ (coordSwap j)) m (q : ℝ)
  have hdiff_zero : σSphere ((segmentFreeSet K₀)ᶜ \ flatFaceGreatCircles K₀) = 0 :=
    measure_mono_null hcover hunion_zero
  have hflat_zero : σSphere (flatFaceGreatCircles K₀) = 0 :=
    (flat_faces_countable_measure_zero_of_gc hgc hK₀ h0K₀).2
  have hcompl_zero : σSphere (segmentFreeSet K)ᶜ = 0 := by
    rw [← hsf_eq]
    have hsub : (segmentFreeSet K₀)ᶜ ⊆
        ((segmentFreeSet K₀)ᶜ \ flatFaceGreatCircles K₀) ∪ flatFaceGreatCircles K₀ := by
      intro u hu
      by_cases h : u ∈ flatFaceGreatCircles K₀
      · exact Or.inr h
      · exact Or.inl ⟨hu, h⟩
    have hle : σSphere (segmentFreeSet K₀)ᶜ ≤
        σSphere ((segmentFreeSet K₀)ᶜ \ flatFaceGreatCircles K₀) + σSphere (flatFaceGreatCircles K₀) :=
      (measure_mono hsub).trans (measure_union_le _ _)
    rw [hdiff_zero, hflat_zero, add_zero] at hle
    exact nonpos_iff_eq_zero.mp hle
  refine ⟨hmeas, ?_⟩
  have h1 := measure_compl hmeas (measure_ne_top σSphere (segmentFreeSet K))
  rw [measure_univ, hcompl_zero] at h1
  have h2 := congrArg (· + σSphere (segmentFreeSet K)) h1
  have hle1 : σSphere (segmentFreeSet K) ≤ 1 := by
    calc
      σSphere (segmentFreeSet K) ≤ σSphere Set.univ := measure_mono (subset_univ _)
      _ = 1 := measure_univ
  rw [zero_add, tsub_add_cancel_of_le hle1] at h2
  exact h2

end Theorem44

end
end Hadwiger3D
