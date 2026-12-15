import Solution.Interfaces

open Set Metric
open scoped Topology

namespace Hadwiger3D

noncomputable section

/-- Characterization of the interior of an irredundant polytope via strict inequalities. -/
lemma IrredundantPolytope.mem_interior_iff (P : IrredundantPolytope) (x : R3) :
    x ∈ interior P.carrier ↔ ∀ i : Fin P.M, inner ℝ (P.n i) x < P.b i := by
  constructor
  · intro hx i
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
    rcases hx with ⟨r, hr, hball⟩
    have hy : x + (r / 2) • P.n i ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by linarith), P.hn i, mul_one]
      linarith
    have hmem : x + (r / 2) • P.n i ∈ P.carrier := hball hy
    have hi := hmem i
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, P.hn i] at hi
    linarith
  · intro hlt
    have hopen : IsOpen {y : R3 | ∀ i : Fin P.M, inner ℝ (P.n i) y < P.b i} := by
      have heq : {y : R3 | ∀ i : Fin P.M, inner ℝ (P.n i) y < P.b i} =
          ⋂ i : Fin P.M, {y : R3 | inner ℝ (P.n i) y < P.b i} := by
        ext y; simp
      rw [heq]
      exact isOpen_iInter_of_finite fun i =>
        isOpen_lt (continuous_const.inner continuous_id) continuous_const
    have hsub : {y : R3 | ∀ i : Fin P.M, inner ℝ (P.n i) y < P.b i} ⊆ P.carrier := by
      intro y hy i
      exact le_of_lt (hy i)
    exact interior_maximal hsub hopen hlt

/-- `0` lies in the interior of any irredundant polytope. -/
lemma IrredundantPolytope.zero_mem_interior (P : IrredundantPolytope) :
    (0 : R3) ∈ interior P.carrier := by
  rw [P.mem_interior_iff]
  intro i
  rw [inner_zero_right]
  exact P.hb i

/-- The carrier of an irredundant polytope is a convex body. -/
lemma IrredundantPolytope.carrier_isConvexBody (P : IrredundantPolytope) :
    IsConvexBody P.carrier := by
  refine ⟨P.compact, ?_, ⟨0, P.zero_mem_interior⟩⟩
  intro x hx y hy a b ha hb hab i
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  calc a * inner ℝ (P.n i) x + b * inner ℝ (P.n i) y
      ≤ a * P.b i + b * P.b i :=
        add_le_add (mul_le_mul_of_nonneg_left (hx i) ha) (mul_le_mul_of_nonneg_left (hy i) hb)
    _ = (a + b) * P.b i := by ring
    _ = P.b i := by rw [hab, one_mul]

/-- Characterization of the frontier of an irredundant polytope. -/
lemma IrredundantPolytope.mem_frontier_iff (P : IrredundantPolytope) (x : R3) :
    x ∈ frontier P.carrier ↔ x ∈ P.carrier ∧ ∃ i : Fin P.M, inner ℝ (P.n i) x = P.b i := by
  have hcl : IsClosed P.carrier := P.compact.isClosed
  rw [frontier, hcl.closure_eq, mem_sdiff, P.mem_interior_iff]
  constructor
  · rintro ⟨hx, hnot⟩
    push Not at hnot
    rcases hnot with ⟨i, hi⟩
    exact ⟨hx, i, le_antisymm (hx i) hi⟩
  · rintro ⟨hx, i, hi⟩
    refine ⟨hx, ?_⟩
    push Not
    exact ⟨i, le_of_eq hi.symm⟩

/-- Strict separation of a compact convex set `K` from a point `y ∉ K` in `ℝ³` by a unit normal. -/
private lemma exists_unit_strict_sep {K : Set R3} (hKc : IsClosed K) (hKconv : Convex ℝ K)
    (hKne : K.Nonempty) {y : R3} (hy : y ∉ K) :
    ∃ (n : R3) (b : ℝ), ‖n‖ = 1 ∧ (∀ x ∈ K, inner ℝ n x < b) ∧ b < inner ℝ n y := by
  obtain ⟨f, u, hfu, huy⟩ := geometric_hahn_banach_closed_point hKconv hKc hy
  let v : R3 := (InnerProductSpace.toDual ℝ R3).symm f
  have hfv : ∀ z : R3, f z = inner ℝ v z := fun z => by
    have := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := R3) (y := f) (x := z)
    exact this.symm
  have hv_ne : v ≠ 0 := by
    intro hv0
    rcases hKne with ⟨x₀, hx₀⟩
    have h1 : f y = 0 := by rw [hfv, hv0, inner_zero_left]
    have h2 : f x₀ = 0 := by rw [hfv, hv0, inner_zero_left]
    linarith [hfu x₀ hx₀]
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  refine ⟨‖v‖⁻¹ • v, ‖v‖⁻¹ * u, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  · intro x hx
    rw [inner_smul_left, RCLike.conj_to_real, ← hfv x]
    exact mul_lt_mul_of_pos_left (hfu x hx) (inv_pos.mpr hv_pos)
  · rw [inner_smul_left, RCLike.conj_to_real, ← hfv y]
    exact mul_lt_mul_of_pos_left huy (inv_pos.mpr hv_pos)

/-- An intersection of at most 3 closed halfspaces containing `0` in its interior cannot be bounded. -/
private lemma four_le_of_compact_halfspaces {m : ℕ} (n : Fin m → R3) (b : Fin m → ℝ)
    (hb : ∀ i, 0 < b i) (hcomp : IsCompact {x : R3 | ∀ i, inner ℝ (n i) x ≤ b i}) :
    4 ≤ m := by
  by_contra hlt
  push Not at hlt
  let L : R3 →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun x i => inner ℝ (n i) x
      map_add' := fun x y => by ext i; exact inner_add_right _ _ _
      map_smul' := fun r x => by ext i; exact inner_smul_right _ _ _ }
  have hex : ∃ v : R3, v ≠ 0 ∧ ∀ i : Fin m, inner ℝ (n i) v ≤ 0 := by
    by_cases hinj : Function.Injective L
    · have hle : Module.finrank ℝ R3 ≤ Module.finrank ℝ (Fin m → ℝ) :=
        LinearMap.finrank_le_finrank_of_injective hinj
      rw [finrank_euclideanSpace_fin, Module.finrank_pi] at hle
      simp only [Fintype.card_fin] at hle
      have hm3 : m = 3 := by omega
      have hsurj : Function.Surjective L := by
        rw [← LinearMap.range_eq_top]
        apply Submodule.eq_top_of_finrank_eq
        rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin, Module.finrank_pi]
        simp [hm3]
      obtain ⟨v, hv⟩ := hsurj (fun _ => -1)
      have hv0 : v ≠ 0 := by
        intro h
        have h0 : L v ⟨0, by omega⟩ = -1 := congrFun hv ⟨0, by omega⟩
        rw [h, map_zero] at h0
        norm_num at h0
      refine ⟨v, hv0, fun i => ?_⟩
      have hi : L v i = -1 := congrFun hv i
      change inner ℝ (n i) v = -1 at hi
      linarith
    · rw [← LinearMap.ker_eq_bot] at hinj
      rw [← ne_eq, Submodule.ne_bot_iff] at hinj
      rcases hinj with ⟨v, hvker, hv0⟩
      refine ⟨v, hv0, fun i => ?_⟩
      have hi : L v i = 0 := congrFun hvker i
      change inner ℝ (n i) v = 0 at hi
      linarith
  rcases hex with ⟨v, hv0, hvle⟩
  obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall (0 : R3)
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let t : ℝ := (max R 0 + 1) / ‖v‖
  have htpos : 0 < t := div_pos (by positivity) hvpos
  have hmem : t • v ∈ {x : R3 | ∀ i, inner ℝ (n i) x ≤ b i} := by
    intro i
    rw [inner_smul_right]
    have h1 : t * inner ℝ (n i) v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos htpos.le (hvle i)
    linarith [hb i]
  have hnorm : ‖t • v‖ ≤ R := by
    have := hR hmem
    rwa [Metric.mem_closedBall, dist_zero_right] at this
  rw [norm_smul, Real.norm_of_nonneg htpos.le] at hnorm
  have heq : t * ‖v‖ = max R 0 + 1 := div_mul_cancel₀ _ hvpos.ne'
  linarith [le_max_left R 0]

/-- Prune a finite compact halfspace intersection to an irredundant polytope with identical carrier. -/
private lemma prune_to_irredundant :
    ∀ (m : ℕ) (n : Fin m → R3) (_ : ∀ i, ‖n i‖ = 1) (b : Fin m → ℝ) (_ : ∀ i, 0 < b i),
      IsCompact {x : R3 | ∀ i, inner ℝ (n i) x ≤ b i} →
      ∃ P : IrredundantPolytope, P.carrier = {x : R3 | ∀ i, inner ℝ (n i) x ≤ b i} := by
  intro m
  induction m with
  | zero =>
    intro n _ b hb hcomp
    exfalso
    have := four_le_of_compact_halfspaces n b hb hcomp
    omega
  | succ m ih =>
    intro n hn b hb hcomp
    by_cases hirr : ∀ i : Fin (m + 1),
        ∃ x : R3, (∀ j, j ≠ i → inner ℝ (n j) x ≤ b j) ∧ b i < inner ℝ (n i) x
    · refine ⟨⟨m + 1, four_le_of_compact_halfspaces n b hb hcomp, n, hn, b, hb, hcomp, hirr⟩,
        rfl⟩
    · push Not at hirr
      rcases hirr with ⟨i₀, hi₀⟩
      let n' : Fin m → R3 := fun j => n (i₀.succAbove j)
      let b' : Fin m → ℝ := fun j => b (i₀.succAbove j)
      have heq : {x : R3 | ∀ j : Fin m, inner ℝ (n' j) x ≤ b' j} =
          {x : R3 | ∀ i : Fin (m + 1), inner ℝ (n i) x ≤ b i} := by
        ext x
        constructor
        · intro hx i
          by_cases h : i = i₀
          · subst h
            exact hi₀ x fun j hj => by
              obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
              exact hx k
          · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h
            exact hx k
        · intro hx j
          exact hx (i₀.succAbove j)
      have hcomp' : IsCompact {x : R3 | ∀ j : Fin m, inner ℝ (n' j) x ≤ b' j} := by
        rwa [heq]
      obtain ⟨P, hP⟩ := ih n' (fun j => hn _) b' (fun j => hb _) hcomp'
      exact ⟨P, hP.trans heq⟩

/-- Lemma 6.2 (Outer polytope approximation): for every convex body `K ⊂ ℝ³` with `0 ∈ int(K)` and
`ε > 0`, there exists an irredundant polytope `P` with `K ⊆ P.carrier` and
`∀ x ∈ P.carrier, (1 + ε)⁻¹ • x ∈ K`. -/
theorem exists_outer_irredundant_polytope {K : Set R3} (hK : IsConvexBody K)
    (h0 : (0 : R3) ∈ interior K) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : IrredundantPolytope, K ⊆ P.carrier ∧ ∀ x ∈ P.carrier, (1 + ε)⁻¹ • x ∈ K := by
  have h1ε : 0 < 1 + ε := by linarith
  let K' : Set R3 := (fun x : R3 => (1 + ε) • x) '' K
  have hK'comp : IsCompact K' := hK.1.image (continuous_const_smul (1 + ε))
  have hK'closed : IsClosed K' := hK'comp.isClosed
  have hK'conv : Convex ℝ K' := hK.2.1.smul (1 + ε)
  -- Step 1: `K ⊆ interior K'`
  have hK_sub_int : K ⊆ interior K' := by
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h0
    rcases h0 with ⟨δ, hδ, hball⟩
    intro x hx
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨ε * δ, mul_pos hε hδ, ?_⟩
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hz : ε⁻¹ • (y - x) ∈ K := by
      apply hball
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
      calc ε⁻¹ * ‖y - x‖ < ε⁻¹ * (ε * δ) := mul_lt_mul_of_pos_left hy (inv_pos.mpr hε)
        _ = δ := by field_simp
    have hconv : (1 + ε)⁻¹ • x + (ε / (1 + ε)) • (ε⁻¹ • (y - x)) ∈ K := by
      refine hK.2.1 hx hz (inv_nonneg.mpr h1ε.le) (div_nonneg hε.le h1ε.le) ?_
      field_simp
    refine ⟨(1 + ε)⁻¹ • x + (ε / (1 + ε)) • (ε⁻¹ • (y - x)), hconv, ?_⟩
    dsimp only
    rw [smul_add, smul_smul, smul_smul, smul_smul]
    have h1 : (1 + ε) * (1 + ε)⁻¹ = 1 := mul_inv_cancel₀ h1ε.ne'
    have h2 : (1 + ε) * (ε / (1 + ε)) * ε⁻¹ = 1 := by field_simp
    rw [h1, h2, one_smul, one_smul, add_sub_cancel]
  have h0K : (0 : R3) ∈ K := interior_subset h0
  have h0K'_int : (0 : R3) ∈ interior K' := hK_sub_int h0K
  -- Step 2: Cover `frontier K'` by open halfspaces separating `y ∈ frontier K'` from `K`
  have hfr_comp : IsCompact (frontier K') := hK'comp.of_isClosed_subset isClosed_frontier
    (by rw [frontier, hK'closed.closure_eq]; exact sdiff_subset)
  have hsep : ∀ y ∈ frontier K', ∃ (n : R3) (b : ℝ),
      ‖n‖ = 1 ∧ 0 < b ∧ (∀ x ∈ K, inner ℝ n x < b) ∧ b < inner ℝ n y := by
    intro y hy
    have hy_notK : y ∉ K := fun h => hy.2 (hK_sub_int h)
    obtain ⟨n, b, hn, hKb, hby⟩ := exists_unit_strict_sep hK.1.isClosed hK.2.1 ⟨0, h0K⟩ hy_notK
    have hbpos : 0 < b := by
      have := hKb 0 h0K
      rwa [inner_zero_right] at this
    exact ⟨n, b, hn, hbpos, hKb, hby⟩
  choose nf bf hnf hbf hKbf hbyf using fun y : frontier K' => hsep y.1 y.2
  have hcover : frontier K' ⊆ ⋃ y : frontier K', {z : R3 | bf y < inner ℝ (nf y) z} := by
    intro y hy
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, hbyf ⟨y, hy⟩⟩
  have hopen : ∀ y : frontier K', IsOpen {z : R3 | bf y < inner ℝ (nf y) z} := fun y =>
    isOpen_lt continuous_const (continuous_const.inner continuous_id)
  obtain ⟨s, hs⟩ := hfr_comp.elim_finite_subcover _ hopen hcover
  -- Reindex the finite subcover `s` by `Fin s.card`
  let e : Fin s.card ≃ s := s.equivFin.symm
  let n0 : Fin s.card → R3 := fun i => nf (e i).1
  let b0 : Fin s.card → ℝ := fun i => bf (e i).1
  have hn0 : ∀ i, ‖n0 i‖ = 1 := fun i => hnf (e i).1
  have hb0 : ∀ i, 0 < b0 i := fun i => hbf (e i).1
  let Q : Set R3 := {z : R3 | ∀ i : Fin s.card, inner ℝ (n0 i) z ≤ b0 i}
  have hK_sub_Q : K ⊆ Q := fun x hx i => le_of_lt (hKbf (e i).1 x hx)
  -- Step 3: Show `Q ⊆ K'`
  have hQ_sub_K' : Q ⊆ K' := by
    intro z hz
    by_contra hz_not
    let T : Set ℝ := {t : ℝ | 0 ≤ t ∧ t ≤ 1 ∧ t • z ∈ K'}
    have h0T : (0 : ℝ) ∈ T := ⟨le_refl 0, zero_le_one, by simpa using interior_subset h0K'_int⟩
    have hTbdd : BddAbove T := ⟨1, fun t ht => ht.2.1⟩
    let tstar : ℝ := sSup T
    have htstar_pos : 0 < tstar := by
      have h0K' : (0 : R3) ∈ K' := interior_subset h0K'_int
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h0K'_int
      rcases h0K'_int with ⟨r, hr, hbr⟩
      have hz0 : z ≠ 0 := by
        intro h0z; rw [h0z] at hz_not; exact hz_not h0K'
      let t₁ : ℝ := min (1 / 2) (r / (2 * ‖z‖))
      have ht₁_pos : 0 < t₁ := lt_min (by norm_num) (div_pos hr (by positivity))
      have ht₁_mem : t₁ ∈ T := by
        refine ⟨ht₁_pos.le, le_trans (min_le_left _ _) (by norm_num), hbr ?_⟩
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht₁_pos.le]
        have hle : t₁ ≤ r / (2 * ‖z‖) := min_le_right _ _
        have hmul : t₁ * ‖z‖ ≤ r / 2 := by
          calc t₁ * ‖z‖ ≤ (r / (2 * ‖z‖)) * ‖z‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg z)
            _ = r / 2 := by field_simp
        linarith
      exact lt_of_lt_of_le ht₁_pos (le_csSup hTbdd ht₁_mem)
    have htstar_le1 : tstar ≤ 1 := csSup_le ⟨0, h0T⟩ (fun t ht => ht.2.1)
    have htstar_mem_K' : tstar • z ∈ K' := by
      have hTclosed : IsClosed T := by
        have h1 : IsClosed {t : ℝ | 0 ≤ t ∧ t ≤ 1} := isClosed_Icc
        have h2 : IsClosed {t : ℝ | t • z ∈ K'} := hK'closed.preimage (continuous_id.smul continuous_const)
        convert h1.inter h2 using 1
        ext t; simp [T, and_assoc]
      have hmemT : tstar ∈ T := hTclosed.csSup_mem ⟨0, h0T⟩ hTbdd
      exact hmemT.2.2
    have htstar_lt1 : tstar < 1 := by
      refine lt_of_le_of_ne htstar_le1 ?_
      intro h1
      rw [h1, one_smul] at htstar_mem_K'
      exact hz_not htstar_mem_K'
    have htstar_fr : tstar • z ∈ frontier K' := by
      rw [frontier, hK'closed.closure_eq]
      refine ⟨htstar_mem_K', ?_⟩
      intro hint
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
      rcases hint with ⟨r, hr, hbr⟩
      have hz0 : z ≠ 0 := by
        intro h0z; rw [h0z] at hz_not; exact hz_not (interior_subset h0K'_int)
      let δ : ℝ := min ((1 - tstar) / 2) (r / (2 * ‖z‖))
      have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos hr (by positivity))
      have hmemT : tstar + δ ∈ T := by
        refine ⟨by linarith, by linarith [min_le_left ((1 - tstar) / 2) (r / (2 * ‖z‖))], hbr ?_⟩
        rw [Metric.mem_ball, dist_eq_norm, add_smul, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hδ_pos.le]
        have hle : δ ≤ r / (2 * ‖z‖) := min_le_right _ _
        have hmul : δ * ‖z‖ ≤ r / 2 := by
          calc δ * ‖z‖ ≤ (r / (2 * ‖z‖)) * ‖z‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg z)
            _ = r / 2 := by field_simp
        linarith
      linarith [le_csSup hTbdd hmemT]
    have hcov := hs htstar_fr
    simp only [mem_iUnion, exists_prop] at hcov
    rcases hcov with ⟨y, hys, hygt⟩
    let i : Fin s.card := e.symm ⟨y, hys⟩
    have hi_eq : e i = ⟨y, hys⟩ := e.apply_symm_apply ⟨y, hys⟩
    have hgt : b0 i < inner ℝ (n0 i) (tstar • z) := by
      simpa [b0, n0, hi_eq] using hygt
    rw [inner_smul_right] at hgt
    have hle := hz i
    have hbpos := hb0 i
    nlinarith
  -- Step 4: `Q` is compact, so prune to an irredundant polytope `P`
  have hQclosed : IsClosed Q := by
    have heq : Q = ⋂ i : Fin s.card, {z : R3 | inner ℝ (n0 i) z ≤ b0 i} := by
      ext z; simp [Q]
    rw [heq]
    exact isClosed_iInter fun i =>
      isClosed_le (continuous_const.inner continuous_id) continuous_const
  have hQcomp : IsCompact Q := hK'comp.of_isClosed_subset hQclosed hQ_sub_K'
  obtain ⟨P, hPeq⟩ := prune_to_irredundant s.card n0 hn0 b0 hb0 hQcomp
  refine ⟨P, ?_, ?_⟩
  · rwa [hPeq]
  · intro x hx
    rw [hPeq] at hx
    rcases hQ_sub_K' hx with ⟨w, hwK, rfl⟩
    rwa [smul_smul, inv_mul_cancel₀ h1ε.ne', one_smul]

end

end Hadwiger3D
