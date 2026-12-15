import Solution.Interfaces
import Solution.Prelims
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology

open Set Metric Filter Finset
open scoped Topology Pointwise

namespace Hadwiger3D
namespace Lassak

noncomputable section

/-- Polar body `K° = {y ∈ ℝ³ : ∀ x ∈ K, ⟨y, x⟩ ≤ 1}`. -/
def polarBody (K : Set R3) : Set R3 :=
  {y : R3 | ∀ x ∈ K, inner ℝ y x ≤ 1}

/-- Active dual face `F_x(K) = {y ∈ K° : ⟨y, x⟩ = 1}` at a boundary point `x`. -/
def activeFace (K : Set R3) (x : R3) : Set R3 :=
  {y : R3 | y ∈ polarBody K ∧ inner ℝ y x = 1}

/-- Active dual faces over a subset `A ⊆ ∂K`. -/
def activeFaceUnion (K A : Set R3) : Set R3 :=
  ⋃ x ∈ A, activeFace K x

lemma polarBody_symm {K : Set R3} (hsymm : ∀ x, x ∈ K ↔ -x ∈ K) (y : R3) :
    y ∈ polarBody K ↔ -y ∈ polarBody K := by
  constructor
  · intro hy x hx
    have h := hy (-x) ((hsymm x).mp hx)
    simpa [inner_neg_left, inner_neg_right] using h
  · intro hy x hx
    have h := hy (-x) ((hsymm x).mp hx)
    simpa [inner_neg_left, inner_neg_right] using h

lemma polarBody_abs_le {K : Set R3} (hsymm : ∀ x, x ∈ K ↔ -x ∈ K)
    {y : R3} (hy : y ∈ polarBody K) {x : R3} (hx : x ∈ K) :
    |inner ℝ y x| ≤ 1 := by
  rw [abs_le]
  refine ⟨?_, hy x hx⟩
  have h := hy (-x) ((hsymm x).mp hx)
  rw [inner_neg_right] at h
  linarith

lemma polarBody_convex (K : Set R3) : Convex ℝ (polarBody K) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab x hx
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  nlinarith [hy₁ x hx, hy₂ x hx]

lemma polarBody_isClosed (K : Set R3) : IsClosed (polarBody K) := by
  have heq : polarBody K = ⋂ x ∈ K, {y : R3 | inner ℝ y x ≤ 1} := by
    ext y; simp [polarBody]
  rw [heq]
  exact isClosed_biInter fun x _ =>
    isClosed_le (continuous_id.inner continuous_const) continuous_const

lemma polarBody_isCompact {K : Set R3} (h0 : (0 : R3) ∈ interior K) :
    IsCompact (polarBody K) := by
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  have hsub : polarBody K ⊆ Metric.closedBall (0 : R3) (2 / r) := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hy0 : y = 0
    · rw [hy0, norm_zero]; positivity
    · have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      let x : R3 := (r / (2 * ‖y‖)) • y
      have hxK : x ∈ K := by
        apply hball
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by positivity)]
        have : r / (2 * ‖y‖) * ‖y‖ = r / 2 := by field_simp [hyn.ne']
        linarith
      have hin := hy x hxK
      dsimp only [x] at hin
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at hin
      have h1 : r / (2 * ‖y‖) * ‖y‖ ^ 2 = r * ‖y‖ / 2 := by field_simp [hyn.ne']
      rw [h1] at hin
      rw [le_div_iff₀ hr_pos]
      linarith
  exact (isCompact_closedBall (0 : R3) (2 / r)).of_isClosed_subset (polarBody_isClosed K) hsub

lemma activeFace_convex (K : Set R3) (x : R3) : Convex ℝ (activeFace K x) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  refine ⟨polarBody_convex K hy₁.1 hy₂.1 ha hb hab, ?_⟩
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hy₁.2, hy₂.2]
  linarith

lemma activeFace_neg {K : Set R3} (hsymm : ∀ x, x ∈ K ↔ -x ∈ K) (x y : R3) :
    y ∈ activeFace K x ↔ -y ∈ activeFace K (-x) := by
  simp only [activeFace, Set.mem_ofPred_eq, inner_neg_left, inner_neg_right, neg_neg]
  exact and_congr_left' (polarBody_symm hsymm y)

lemma activeFace_nonempty {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    {x : R3} (hx : x ∈ frontier K) : (activeFace K x).Nonempty := by
  obtain ⟨n, hn1, hnsup⟩ := exists_supporting_normal hK hx
  have hpos : 0 < inner ℝ n x := by
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
    have hrn : (r / 2) • n ∈ K := by
      apply hball
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity), hn1, mul_one]
      linarith
    have hle := hnsup _ hrn
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hn1] at hle
    linarith
  refine ⟨(inner ℝ n x)⁻¹ • n, ?_, ?_⟩
  · intro z hz
    rw [real_inner_smul_left]
    have hle := hnsup z hz
    calc (inner ℝ n x)⁻¹ * inner ℝ n z ≤ (inner ℝ n x)⁻¹ * inner ℝ n x :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpos.le)
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  · rw [real_inner_smul_left, inv_mul_cancel₀ hpos.ne']

/-- Exact polar characterization of illumination at a boundary point `x ∈ ∂K`. -/
theorem illuminates_iff_activeFace {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    {x : R3} (hx : x ∈ frontier K) {u : R3} (hu : u ≠ 0) :
    Illuminates K u x ↔ ∀ y ∈ activeFace K x, inner ℝ y u < 0 := by
  constructor
  · rintro ⟨_, t, ht, hxt⟩ y hy
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hxt)
    have hyn : y ≠ 0 := fun h => by have := hy.2; rw [h, inner_zero_left] at this; norm_num at this
    have hyn_pos : 0 < ‖y‖ := norm_pos_iff.mpr hyn
    let z : R3 := (x + t • u) + (r / (2 * ‖y‖)) • y
    have hzK : z ∈ K := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      have : r / (2 * ‖y‖) * ‖y‖ = r / 2 := by field_simp [hyn_pos.ne']
      linarith
    have hle := hy.1 z hzK
    dsimp only [z] at hle
    rw [inner_add_right, inner_add_right, hy.2, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq] at hle
    have hpos_term : 0 < r / (2 * ‖y‖) * ‖y‖ ^ 2 := by positivity
    by_contra hge
    push Not at hge
    have : 0 ≤ t * inner ℝ y u := mul_nonneg ht.le hge
    linarith
  · intro hneg
    refine ⟨hu, ?_⟩
    by_contra hno
    push Not at hno
    have hex_y : ∀ n : ℕ, ∃ y ∈ polarBody K,
        1 ≤ inner ℝ y (x + ((1 : ℝ) / ((n : ℝ) + 1)) • u) := by
      intro n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      let p : R3 := x + ((1 : ℝ) / ((n : ℝ) + 1)) • u
      have hp_not_int : p ∉ interior K := hno _ hpos
      obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hK.convex_interior isOpen_interior hp_not_int
      let v : R3 := (InnerProductSpace.toDual ℝ R3).symm f
      have hv : ∀ z : R3, inner ℝ v z = f z := fun z => by simp [v]
      have hfp_pos : 0 < inner ℝ v p := by
        have hlt := hf 0 h0
        rw [← hv 0, ← hv p, inner_zero_right] at hlt
        exact hlt
      let M : ℝ := supportFn K v
      have hM_le : M ≤ inner ℝ v p := by
        rw [supportFn_le_iff hK.isCompact hK.nonempty]
        intro z hz
        rw [← convexBody_closure_interior hK] at hz
        have hcont : Continuous (fun w : R3 => inner ℝ v w) :=
          continuous_const.inner continuous_id
        have hle_int : ∀ w ∈ interior K, inner ℝ v w ≤ inner ℝ v p := fun w hw => by
          rw [hv w, hv p]; exact (hf w hw).le
        rw [real_inner_comm]
        exact le_on_closure hle_int hcont.continuousOn continuousOn_const hz
      have hM_pos : 0 < M := by
        obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
        have hv_ne : v ≠ 0 := fun h => by rw [h, inner_zero_left] at hfp_pos; exact lt_irrefl 0 hfp_pos
        have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
        have hmem : (r / (2 * ‖v‖)) • v ∈ K := by
          apply hball
          rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (by positivity)]
          have : r / (2 * ‖v‖) * ‖v‖ = r / 2 := by field_simp [hvn.ne']
          linarith
        have hin := inner_le_supportFn hK.isCompact hmem v
        rw [real_inner_comm] at hin
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at hin
        exact lt_of_lt_of_le (by positivity) hin
      refine ⟨M⁻¹ • v, ?_, ?_⟩
      · intro z hz
        rw [real_inner_smul_left]
        have hin : inner ℝ v z ≤ M := by
          rw [real_inner_comm]
          exact inner_le_supportFn hK.isCompact hz v
        calc M⁻¹ * inner ℝ v z ≤ M⁻¹ * M := mul_le_mul_of_nonneg_left hin (inv_nonneg.mpr hM_pos.le)
          _ = 1 := inv_mul_cancel₀ hM_pos.ne'
      · rw [real_inner_smul_left]
        calc (1 : ℝ) = M⁻¹ * M := (inv_mul_cancel₀ hM_pos.ne').symm
          _ ≤ M⁻¹ * inner ℝ v p := mul_le_mul_of_nonneg_left hM_le (inv_nonneg.mpr hM_pos.le)
    choose y hy_pol hy_ge using hex_y
    obtain ⟨y₀, hy₀_pol, φ, hφ_strict, hy_lim⟩ := (polarBody_isCompact h0).tendsto_subseq hy_pol
    have hε_lim : Tendsto (fun k : ℕ => ((1 : ℝ) / ((φ k : ℝ) + 1))) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_strict.tendsto_atTop
    have hp_lim : Tendsto (fun k : ℕ => x + ((1 : ℝ) / ((φ k : ℝ) + 1)) • u) atTop (𝓝 x) := by
      simpa using tendsto_const_nhds.add (hε_lim.smul_const u)
    have hin_lim : Tendsto (fun k : ℕ => inner ℝ (y (φ k)) (x + ((1 : ℝ) / ((φ k : ℝ) + 1)) • u))
        atTop (𝓝 (inner ℝ y₀ x)) := hy_lim.inner hp_lim
    have hge1 : 1 ≤ inner ℝ y₀ x :=
      ge_of_tendsto hin_lim (Eventually.of_forall fun k => hy_ge (φ k))
    have hxK : x ∈ K := by
      rw [convexBody_frontier_eq hK] at hx; exact hx.1
    have hy₀_face : y₀ ∈ activeFace K x :=
      ⟨hy₀_pol, le_antisymm (hy₀_pol x hxK) hge1⟩
    have hnonneg_k : ∀ k : ℕ, 0 ≤ inner ℝ (y (φ k)) u := by
      intro k
      have h1 := hy_ge (φ k)
      rw [inner_add_right, real_inner_smul_right] at h1
      have h2 := hy_pol (φ k) x hxK
      have hpos : (0 : ℝ) < 1 / ((φ k : ℝ) + 1) := by positivity
      nlinarith
    have hnonneg : 0 ≤ inner ℝ y₀ u :=
      ge_of_tendsto (hy_lim.inner tendsto_const_nhds) (Eventually.of_forall hnonneg_k)
    linarith [hneg y₀ hy₀_face]

/-- Compactness of `⋃_{x ∈ A} F_x(K)` for compact `A ⊆ ∂K`. -/
lemma activeFaceUnion_isCompact {K A : Set R3} (h0 : (0 : R3) ∈ interior K) (hA : IsCompact A) :
    IsCompact (activeFaceUnion K A) := by
  have hsub : activeFaceUnion K A ⊆ polarBody K := by
    rintro y ⟨_, ⟨x, rfl⟩, ⟨_, ⟨_, rfl⟩, hy⟩⟩
    exact hy.1
  refine (polarBody_isCompact h0).of_isClosed_subset ?_ hsub
  rw [← isSeqClosed_iff_isClosed]
  intro y y₀ hy hlim
  have hex : ∀ n, ∃ x ∈ A, y n ∈ activeFace K x := fun n => by
    simpa [activeFaceUnion] using hy n
  choose x hxA hyx using hex
  obtain ⟨x₀, hx₀A, φ, hφ_strict, hx_lim⟩ := hA.tendsto_subseq hxA
  have hy_sub : Tendsto (y ∘ φ) atTop (𝓝 y₀) := hlim.comp hφ_strict.tendsto_atTop
  have hpol : y₀ ∈ polarBody K :=
    (polarBody_isClosed K).mem_of_tendsto hlim (Eventually.of_forall fun n => (hyx n).1)
  have heq1 : inner ℝ y₀ x₀ = 1 :=
    tendsto_nhds_unique (hy_sub.inner hx_lim) (by simpa [Function.comp] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).congr fun k =>
        ((hyx (φ k)).2).symm)
  exact mem_biUnion hx₀A ⟨hpol, heq1⟩

/-- Openness of illumination around a compact subset `A ⊆ ∂K`. -/
lemma illuminates_open_nhds {K A : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    (hA : IsCompact A) (hAfr : A ⊆ frontier K) {u : R3}
    (hu : ∀ x ∈ A, Illuminates K u x) :
    ∃ δ > 0, ∀ x ∈ frontier K, (∃ a ∈ A, dist x a < δ) → Illuminates K u x := by
  by_cases hAne : A.Nonempty
  · obtain ⟨a₀, ha₀⟩ := hAne
    have hu_ne : u ≠ 0 := (hu a₀ ha₀).1
    by_contra hno
    push Not at hno
    have hex : ∀ n : ℕ, ∃ x ∈ frontier K, (∃ a ∈ A, dist x a < 1 / ((n : ℝ) + 1)) ∧
        ¬ Illuminates K u x := fun n => hno (1 / ((n : ℝ) + 1)) (by positivity)
    choose x hxfr hxa hnot using hex
    choose a haA hdist using hxa
    have hex_y : ∀ n : ℕ, ∃ y ∈ activeFace K (x n), 0 ≤ inner ℝ y u := by
      intro n
      have h := (illuminates_iff_activeFace hK h0 (hxfr n) hu_ne).not.mp (hnot n)
      push Not at h
      exact h
    choose y hyface hyge using hex_y
    obtain ⟨a₀', ha₀'A, φ, hφ_strict, ha_lim⟩ := hA.tendsto_subseq haA
    obtain ⟨y₀, hy₀_pol, ψ, hψ_strict, hy_lim⟩ :=
      (polarBody_isCompact h0).tendsto_subseq (fun k => (hyface (φ k)).1)
    let σ : ℕ → ℕ := φ ∘ ψ
    have hσ_tendsto : Tendsto σ atTop atTop := (hφ_strict.comp hψ_strict).tendsto_atTop
    have haσ_lim : Tendsto (fun j => a (σ j)) atTop (𝓝 a₀') := ha_lim.comp hψ_strict.tendsto_atTop
    have hxσ_lim : Tendsto (fun j => x (σ j)) atTop (𝓝 a₀') := by
      rw [Metric.tendsto_atTop] at haσ_lim ⊢
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := haσ_lim (ε / 2) (by linarith)
      obtain ⟨N₂, hN₂⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ_tendsto).eventually
        (Metric.ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < ε / 2 by linarith)) |>.exists_forall_of_atTop
      refine ⟨max N₁ N₂, fun j hj => ?_⟩
      have h1 := hN₁ j (le_of_max_le_left hj)
      have h2 := hN₂ j (le_of_max_le_right hj)
      simp only [Function.comp_apply, Real.dist_eq, sub_zero,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / ((σ j : ℝ) + 1))] at h2
      have h3 := hdist (σ j)
      calc dist (x (σ j)) a₀' ≤ dist (x (σ j)) (a (σ j)) + dist (a (σ j)) a₀' := dist_triangle _ _ _
        _ < 1 / ((σ j : ℝ) + 1) + ε / 2 := add_lt_add h3 h1
        _ < ε := by linarith
    have heq1 : inner ℝ y₀ a₀' = 1 :=
      tendsto_nhds_unique (hy_lim.inner hxσ_lim)
        ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).congr fun j =>
          ((hyface (σ j)).2).symm)
    have hge0 : 0 ≤ inner ℝ y₀ u :=
      ge_of_tendsto (hy_lim.inner tendsto_const_nhds) (Eventually.of_forall fun j => hyge (σ j))
    have hlt0 := (illuminates_iff_activeFace hK h0 (hAfr ha₀'A) hu_ne).mp (hu a₀' ha₀'A)
      y₀ ⟨hy₀_pol, heq1⟩
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hAne
    refine ⟨1, zero_lt_one, fun x _ ⟨a, ha, _⟩ => ?_⟩
    rw [hAne] at ha
    exact ha.elim

/-- Carathéodory compactness: in a finite-dimensional real normed space, the convex hull of a
compact set is compact. -/
lemma isCompact_convexHull_of_isCompact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Set E} (hS : IsCompact S) :
    IsCompact (convexHull ℝ S) := by
  by_cases hSne : S.Nonempty
  · let d : ℕ := Module.finrank ℝ E + 1
    let Φ : (Fin d → ℝ) × (Fin d → E) → E := fun p => ∑ i : Fin d, p.1 i • p.2 i
    have hΦ_cont : Continuous Φ :=
      continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)
    have hdom_comp : IsCompact (stdSimplex ℝ (Fin d) ×ˢ Set.pi Set.univ (fun _ : Fin d => S)) :=
      (isCompact_stdSimplex ℝ (Fin d)).prod (isCompact_univ_pi fun _ => hS)
    have heq : convexHull ℝ S = Φ '' (stdSimplex ℝ (Fin d) ×ˢ Set.pi Set.univ (fun _ : Fin d => S)) := by
      apply Set.Subset.antisymm
      · intro z hz
        rw [convexHull_eq_union] at hz
        simp only [Set.mem_iUnion, exists_prop] at hz
        obtain ⟨t, ht_sub, ht_ind, hz_t⟩ := hz
        have ht_card : t.card ≤ d := by
          have hle := ht_ind.card_le_finrank_succ
          rw [Fintype.card_coe] at hle
          exact le_trans hle (Nat.add_le_add_right (Submodule.finrank_le _) 1)
        rw [Finset.convexHull_eq] at hz_t
        obtain ⟨w, hw0, hw1, hsum⟩ := hz_t
        rw [Finset.centerMass_eq_of_sum_1 t id hw1] at hsum
        obtain ⟨x₀, hx₀⟩ := hSne
        let e : Fin t.card ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
        let lam : Fin d → ℝ := fun i =>
          if h : i.val < t.card then w (e ⟨i.val, h⟩).1 else 0
        let pts : Fin d → E := fun i =>
          if h : i.val < t.card then (e ⟨i.val, h⟩).1 else x₀
        have himg_inj : Set.InjOn (Fin.castLE ht_card) (Finset.univ : Finset (Fin t.card)) :=
          fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin d → ℕ) h)
        refine ⟨(lam, pts), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
        · intro i
          dsimp only [lam]
          split_ifs with h
          · exact hw0 _ (e ⟨i.val, h⟩).2
          · exact le_rfl
        · change ∑ i : Fin d, lam i = 1
          have hsub : ∑ i : Fin d, lam i =
              ∑ i ∈ Finset.univ.image (Fin.castLE ht_card), lam i := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun i _ hni => ?_
            dsimp only [lam]
            rw [dif_neg]
            intro hlt
            exact hni (Finset.mem_image.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          rw [hsub, Finset.sum_image himg_inj]
          have h1 : ∑ j : Fin t.card, lam (Fin.castLE ht_card j) = ∑ j : Fin t.card, w (e j).1 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [lam, Fin.val_castLE, j.isLt, ↓reduceDIte, Fin.eta]
          rw [h1, Equiv.sum_comp e (fun x : t => w x.1), Finset.sum_coe_sort t w]
          exact hw1
        · intro i _
          dsimp only [pts]
          split_ifs with h
          · exact ht_sub (e ⟨i.val, h⟩).2
          · exact hx₀
        · change ∑ i : Fin d, lam i • pts i = z
          have hsub : ∑ i : Fin d, lam i • pts i =
              ∑ i ∈ Finset.univ.image (Fin.castLE ht_card), lam i • pts i := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun i _ hni => ?_
            have hnot : ¬ i.val < t.card := fun hlt =>
              hni (Finset.mem_image.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            simp only [lam, dif_neg hnot, zero_smul]
          rw [hsub, Finset.sum_image himg_inj]
          have h1 : ∑ j : Fin t.card, lam (Fin.castLE ht_card j) • pts (Fin.castLE ht_card j) =
              ∑ j : Fin t.card, w (e j).1 • (e j).1 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [lam, pts, Fin.val_castLE, j.isLt, ↓reduceDIte, Fin.eta]
          rw [h1, Equiv.sum_comp e (fun x : t => w x.1 • x.1), Finset.sum_coe_sort t (fun x => w x • x)]
          simpa using hsum
      · rintro _ ⟨⟨lam, pts⟩, ⟨⟨hlam0, hlam1⟩, hpts⟩, rfl⟩
        dsimp only [Φ]
        rw [← Finset.centerMass_eq_of_sum_1 Finset.univ pts hlam1]
        exact (convex_convexHull ℝ S).centerMass_mem (fun i _ => hlam0 i) (by rw [hlam1]; exact zero_lt_one)
          (fun i _ => subset_convexHull ℝ S (hpts i trivial))
    rw [heq]
    exact hdom_comp.image hΦ_cont
  · rw [Set.not_nonempty_iff_eq_empty] at hSne
    rw [hSne, convexHull_empty]
    exact isCompact_empty

/-- Compact-set unilluminability criterion: a nonempty compact subset `A ⊆ ∂K` admits no single
illuminating direction iff `0 ∈ conv(⋃_{x ∈ A} F_x(K))`. -/
theorem not_exists_illuminates_iff_zero_mem_convexHull {K A : Set R3}
    (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    (hA : IsCompact A) (hAne : A.Nonempty) (hAfr : A ⊆ frontier K) :
    (¬ ∃ u : R3, ∀ x ∈ A, Illuminates K u x) ↔
      (0 : R3) ∈ convexHull ℝ (activeFaceUnion K A) := by
  let F : Set R3 := activeFaceUnion K A
  have hFcomp : IsCompact F := activeFaceUnion_isCompact h0 hA
  have hFne : F.Nonempty := by
    obtain ⟨a, ha⟩ := hAne
    obtain ⟨y, hy⟩ := activeFace_nonempty hK h0 (hAfr ha)
    exact ⟨y, mem_biUnion ha hy⟩
  have hCcomp : IsCompact (convexHull ℝ F) := isCompact_convexHull_of_isCompact hFcomp
  have hCconv : Convex ℝ (convexHull ℝ F) := convex_convexHull ℝ F
  have hCne : (convexHull ℝ F).Nonempty := hFne.mono (subset_convexHull ℝ F)
  constructor
  · intro hno
    by_contra h0not
    obtain ⟨w, hw_ne, hsep⟩ :=
      exists_strict_separating_vector hCne hCcomp.isClosed hCconv h0not
    apply hno
    refine ⟨w, fun x hx => ?_⟩
    rw [illuminates_iff_activeFace hK h0 (hAfr hx) hw_ne]
    intro y hy
    have hyC : y ∈ convexHull ℝ F := subset_convexHull ℝ F (mem_biUnion hx hy)
    have hle := hsep y hyC
    rw [inner_zero_right, zero_sub, real_inner_comm] at hle
    have hpos : 0 < ‖w‖ ^ 2 := by positivity
    linarith
  · rintro h0mem ⟨u, hu⟩
    obtain ⟨a₀, ha₀⟩ := hAne
    have hu_ne : u ≠ 0 := (hu a₀ ha₀).1
    have hneg_F : ∀ y ∈ F, inner ℝ y u < 0 := by
      rintro y hy
      dsimp only [F, activeFaceUnion] at hy
      rw [mem_iUnion₂] at hy
      obtain ⟨x, hxA, hyx⟩ := hy
      exact (illuminates_iff_activeFace hK h0 (hAfr hxA) hu_ne).mp (hu x hxA) y hyx
    have hsub : F ⊆ {y : R3 | inner ℝ y u < 0} := hneg_F
    have hconv_half : Convex ℝ {y : R3 | inner ℝ y u < 0} := by
      intro y₁ hy₁ y₂ hy₂ a b ha hb hab
      have h1 : inner ℝ y₁ u < 0 := hy₁
      have h2 : inner ℝ y₂ u < 0 := hy₂
      change inner ℝ (a • y₁ + b • y₂) u < 0
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      by_cases ha0 : a = 0
      · subst ha0; simp only [zero_mul, zero_add] at hab ⊢; rw [hab, one_mul]; exact h2
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        nlinarith
    have h0neg : inner ℝ (0 : R3) u < 0 := convexHull_min hsub hconv_half h0mem
    rw [inner_zero_left] at h0neg
    exact lt_irrefl 0 h0neg

/-- Extracting a finite strictly positive convex combination `∑ y ∈ t, w y • y = 0` from
`0 ∈ conv(S)`. -/
lemma exists_finset_pos_combo_of_mem_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} {z : E} (hz : z ∈ convexHull ℝ S) :
    ∃ (t : Finset E) (w : E → ℝ),
      t.Nonempty ∧ (∀ y ∈ t, y ∈ S) ∧ (∀ y ∈ t, 0 < w y) ∧
      (∑ y ∈ t, w y = 1) ∧ ∑ y ∈ t, w y • y = z := by
  classical
  rw [_root_.convexHull_eq] at hz
  obtain ⟨ι, s, w, p, hw0, hw1, hp, hsum⟩ := hz
  rw [Finset.centerMass_eq_of_sum_1 s p hw1] at hsum
  let s' : Finset ι := s.filter (fun i => 0 < w i)
  have hs'_sub : s' ⊆ s := Finset.filter_subset _ _
  have hw_zero_off : ∀ i ∈ s, i ∉ s' → w i = 0 := by
    intro i hi hni
    simp only [s', Finset.mem_filter, not_and, not_lt] at hni
    exact le_antisymm (hni hi) (hw0 i hi)
  have hsum_w : ∑ i ∈ s', w i = 1 := by
    rw [← hw1]
    exact (Finset.sum_subset hs'_sub fun i hi hni => hw_zero_off i hi hni)
  have hsum_v : ∑ i ∈ s', w i • p i = z := by
    rw [← hsum]
    exact Finset.sum_subset hs'_sub fun i hi hni => by rw [hw_zero_off i hi hni, zero_smul]
  let t : Finset E := s'.image p
  let wt : E → ℝ := fun y => ∑ i ∈ s'.filter (fun i => p i = y), w i
  have ht_ne : t.Nonempty := by
    have hs'_ne : s'.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h, Finset.sum_empty] at hsum_w
      norm_num at hsum_w
    exact hs'_ne.image p
  refine ⟨t, wt, ht_ne, ?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    exact hp i (hs'_sub hi)
  · intro y hy
    obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.mp hy
    have hpos_i₀ : 0 < w i₀ := (Finset.mem_filter.mp hi₀).2
    have hmem_fib : i₀ ∈ s'.filter (fun i => p i = p i₀) :=
      Finset.mem_filter.mpr ⟨hi₀, rfl⟩
    exact Finset.sum_pos' (fun i hi => le_of_lt (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2)
      ⟨i₀, hmem_fib, hpos_i₀⟩
  · dsimp only [wt, t]
    rw [Finset.sum_fiberwise_of_maps_to (g := p) (fun i hi => Finset.mem_image_of_mem p hi)]
    exact hsum_w
  · dsimp only [wt, t]
    have heq : ∑ y ∈ s'.image p, (∑ i ∈ s'.filter (fun i => p i = y), w i) • y =
        ∑ y ∈ s'.image p, ∑ i ∈ s'.filter (fun i => p i = y), w i • p i := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.mp hi).2]
    rw [heq, Finset.sum_fiberwise_of_maps_to (g := p) (fun i hi => Finset.mem_image_of_mem p hi)]
    exact hsum_v

end

end Lassak
end Hadwiger3D
