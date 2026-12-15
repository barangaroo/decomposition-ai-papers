import Solution.Interfaces
import Solution.Prelims
import Solution.Spherical
import Solution.JohnMeanWidth
import Solution.SegmentFree
import Solution.PolytopeShadow

open Set Metric Filter MeasureTheory
open scoped ENNReal Topology Pointwise

namespace Hadwiger3D

noncomputable section

/-! ### Comparison and approximation helpers for Theorem 6.5 -/

/-- General gauge scaling comparison: if `B` is absorbent and `c⁻¹ • B ⊆ A` (`c > 0`),
then `gauge A v ≤ c * gauge B v` for all `v`. -/
private lemma gauge_le_mul_of_inv_smul_subset {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : Set E} (h0B : (0 : E) ∈ interior B) {c : ℝ} (hc : 0 < c)
    (hsub : ∀ x ∈ B, c⁻¹ • x ∈ A) (v : E) :
    gauge A v ≤ c * gauge B v := by
  have hle : c⁻¹ * gauge A v ≤ gauge B v := by
    unfold gauge
    have hne : {r : ℝ | 0 < r ∧ v ∈ r • B}.Nonempty := by
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0B)
      let r : ℝ := (2 * ‖v‖ + 1) / δ
      have hr : 0 < r := div_pos (by positivity) hδ
      refine ⟨r, hr, r⁻¹ • v, hball ?_, by dsimp only; rw [smul_inv_smul₀ hr.ne']⟩
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      dsimp only [r]
      rw [inv_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ‖v‖ + 1)]
      nlinarith [norm_nonneg v]
    refine le_csInf hne ?_
    rintro r ⟨hr_pos, hr_mem⟩
    rcases hr_mem with ⟨x, hxB, rfl⟩
    have hxA : c⁻¹ • x ∈ A := hsub x hxB
    have hmemA : r • x ∈ (c * r) • A := by
      refine ⟨c⁻¹ • x, hxA, ?_⟩
      dsimp only
      rw [smul_smul, mul_comm c r, mul_assoc, mul_inv_cancel₀ hc.ne', mul_one]
    have hg : gauge A (r • x) ≤ c * r :=
      gauge_le_of_mem (mul_nonneg hc.le hr_pos.le) hmemA
    calc c⁻¹ * gauge A (r • x) ≤ c⁻¹ * (c * r) :=
          mul_le_mul_of_nonneg_left hg (inv_nonneg.mpr hc.le)
      _ = r := by field_simp [hc.ne']
  calc gauge A v = c * (c⁻¹ * gauge A v) := by field_simp [hc.ne']
    _ ≤ c * gauge B v := mul_le_mul_of_nonneg_left hle hc.le

/-- Comparison inequalities between `S = halvedDiff K` and `SP = halvedDiff P.carrier`
for an outer irredundant polytope `P` satisfying `K ⊆ P.carrier` and `(1 + ε)⁻¹ • P.carrier ⊆ K`. -/
private lemma outer_polytope_comparisons {K : Set R3} (hK : IsConvexBody K)
    (hB : Metric.closedBall (0 : R3) 1 ⊆ halvedDiff K)
    {ε : ℝ} (hε : 0 < ε) {P : IrredundantPolytope}
    (hKsub : K ⊆ P.carrier) (hPsub : ∀ x ∈ P.carrier, (1 + ε)⁻¹ • x ∈ K) :
    (∀ v : R3, gauge (halvedDiff K) v ≤ (1 + ε) * ‖v‖) ∧
    (∀ u : R3, supportFn (halvedDiff P.carrier) u ≤ (1 + ε) * supportFn (halvedDiff K) u) := by
  have h1ε : 0 < 1 + ε := by linarith
  have hS_sub_SP : halvedDiff K ⊆ halvedDiff P.carrier := by
    rintro z ⟨x, hx, y, hy, rfl⟩
    exact ⟨x, hKsub hx, y, hKsub hy, rfl⟩
  have hSP_inv_sub : ∀ z ∈ halvedDiff P.carrier, (1 + ε)⁻¹ • z ∈ halvedDiff K := by
    rintro z ⟨x, hx, y, hy, rfl⟩
    refine ⟨(1 + ε)⁻¹ • x, hPsub x hx, (1 + ε)⁻¹ • y, hPsub y hy, ?_⟩
    rw [← smul_sub, smul_comm]
  have hSP_body : IsConvexBody (halvedDiff P.carrier) :=
    halvedDiff_isConvexBody P.carrier_isConvexBody
  have hSP_0 : (0 : R3) ∈ interior (halvedDiff P.carrier) :=
    zero_mem_interior_halvedDiff P.carrier_isConvexBody
  have hS_body : IsConvexBody (halvedDiff K) := halvedDiff_isConvexBody hK
  constructor
  · intro v
    have h1 : gauge (halvedDiff K) v ≤ (1 + ε) * gauge (halvedDiff P.carrier) v :=
      gauge_le_mul_of_inv_smul_subset hSP_0 h1ε hSP_inv_sub v
    have hball : Metric.ball (0 : R3) 1 ⊆ halvedDiff P.carrier :=
      Metric.ball_subset_closedBall.trans (hB.trans hS_sub_SP)
    have h2 : gauge (halvedDiff P.carrier) v ≤ ‖v‖ := by
      simpa using mul_gauge_le_norm (s := halvedDiff P.carrier) (r := (1 : ℝ)) (x := v) hball
    exact h1.trans (mul_le_mul_of_nonneg_left h2 h1ε.le)
  · intro u
    rw [supportFn_le_iff hSP_body.isCompact hSP_body.nonempty]
    intro z hz
    have hzS : (1 + ε)⁻¹ • z ∈ halvedDiff K := hSP_inv_sub z hz
    have hin : inner ℝ ((1 + ε)⁻¹ • z) u ≤ supportFn (halvedDiff K) u :=
      inner_le_supportFn hS_body.isCompact hzS u
    rw [real_inner_smul_left] at hin
    calc inner ℝ z u = (1 + ε) * ((1 + ε)⁻¹ * inner ℝ z u) := by field_simp [h1ε.ne']
      _ ≤ (1 + ε) * supportFn (halvedDiff K) u := mul_le_mul_of_nonneg_left hin h1ε.le

/-- Pointwise convergence `γ_k(θ) → γ(θ)` for outer polytopes `P_k` with `K ⊆ P_k ⊆ (1 + ε_k) K`,
`ε_k = 1 / (k + 1)`, along a direction `w ∈ S(K) ∩ ⋂_k G(P_k)`. -/
private lemma radialShadowCurve_tendsto_of_outer_polytopes
    {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    {P : ℕ → IrredundantPolytope}
    (hKsub : ∀ k, K ⊆ (P k).carrier)
    (hPsub : ∀ k, ∀ x ∈ (P k).carrier, (1 + (1 : ℝ) / ((k : ℝ) + 1))⁻¹ • x ∈ K)
    {w : S2} (hwK : w ∈ segmentFreeSet K) (hwP : ∀ k, w ∈ (P k).goodDirs)
    {e1 e2 : Perp w.1} (horth : IsOrthonormalPair e1 e2) (θ : ℝ) :
    Tendsto (fun k => radialShadowCurve (P k).carrier w.1 e1 e2 θ) atTop
      (𝓝 (radialShadowCurve K w.1 e1 e2 θ)) := by
  let ε : ℕ → ℝ := fun k => (1 : ℝ) / ((k : ℝ) + 1)
  have hε_pos : ∀ k, 0 < ε k := fun k => by dsimp only [ε]; positivity
  have h1ε_pos : ∀ k, 0 < 1 + ε k := fun k => by linarith [hε_pos k]
  have hε_lim : Tendsto ε atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h1ε_lim : Tendsto (fun k => 1 + ε k) atTop (𝓝 (1 : ℝ)) := by
    simpa using tendsto_const_nhds.add hε_lim
  have h1ε_inv_lim : Tendsto (fun k => (1 + ε k)⁻¹) atTop (𝓝 (1 : ℝ)) := by
    simpa using h1ε_lim.inv₀ one_ne_zero
  let D : Set (Perp w.1) := piW w.1 '' K
  let Dk : ℕ → Set (Perp w.1) := fun k => piW w.1 '' (P k).carrier
  have hDcomp : IsCompact D := hK.isCompact.image (piW w.1).continuous
  have h0D : (0 : Perp w.1) ∈ interior D := by
    rw [← piW_image_interior hK w]
    exact ⟨0, h0, map_zero _⟩
  have hDabs : Absorbent ℝ D := absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp h0D)
  have h0Dk : ∀ k, (0 : Perp w.1) ∈ interior (Dk k) := fun k => by
    rw [← piW_image_interior (P k).carrier_isConvexBody w]
    exact ⟨0, (P k).zero_mem_interior, map_zero _⟩
  -- Step 1: Convergence of the radial gauge `gauge (Dk k) (uVec e1 e2 θ) → gauge D (uVec e1 e2 θ)`
  let u : Perp w.1 := uVec e1 e2 θ
  have hu_norm : ‖u‖ = 1 := norm_uVec horth θ
  have hgauge_D_pos : 0 < gauge D u := by
    obtain ⟨R₀, hR₀⟩ := hDcomp.isBounded.subset_closedBall (0 : Perp w.1)
    let R : ℝ := max R₀ 1
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hD_ball : D ⊆ Metric.closedBall (0 : Perp w.1) R :=
      hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
    have hlb : ‖u‖ / R ≤ gauge D u := le_gauge_of_subset_closedBall hDabs hR_pos.le hD_ball
    rw [hu_norm] at hlb
    exact lt_of_lt_of_le (div_pos one_pos hR_pos) hlb
  have hgauge_lim : Tendsto (fun k => gauge (Dk k) u) atTop (𝓝 (gauge D u)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun k => (1 + ε k)⁻¹ * gauge D u) (h := fun _ => gauge D u)
      (by simpa using h1ε_inv_lim.mul_const (gauge D u)) tendsto_const_nhds ?_ ?_
    · intro k
      have hinv : ∀ z ∈ Dk k, (1 + ε k)⁻¹ • z ∈ D := by
        rintro _ ⟨x, hxP, rfl⟩
        exact ⟨(1 + ε k)⁻¹ • x, hPsub k x hxP, map_smul (piW w.1) _ x⟩
      have hle := gauge_le_mul_of_inv_smul_subset (h0Dk k) (h1ε_pos k) hinv u
      calc (1 + ε k)⁻¹ * gauge D u ≤ (1 + ε k)⁻¹ * ((1 + ε k) * gauge (Dk k) u) :=
            mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (h1ε_pos k).le)
        _ = gauge (Dk k) u := by field_simp [(h1ε_pos k).ne']
    · intro k
      exact gauge_mono hDabs (image_mono (hKsub k)) u
  -- Step 2: Convergence of projections `π_w(γ_k(θ)) → z_w(θ)`
  have hproj_lim : Tendsto (fun k => piW w.1 (radialShadowCurve (P k).carrier w.1 e1 e2 θ)) atTop
      (𝓝 (radialShadowProj K w.1 e1 e2 θ)) := by
    have heq : (fun k => piW w.1 (radialShadowCurve (P k).carrier w.1 e1 e2 θ)) =
        fun k => (gauge (Dk k) u)⁻¹ • u := by
      funext k
      have hwPk : w ∈ segmentFreeSet (P k).carrier :=
        (goodDirs_isOpen_and_measure_one (P k)).2.2 (hwP k)
      have hspec := radialShadowCurve_spec (P k).carrier_isConvexBody (P k).zero_mem_interior
        hwPk horth
      exact (hspec.2.2.1 θ).2
    rw [heq]
    exact (hgauge_lim.inv₀ hgauge_D_pos.ne').smul_const u
  -- Step 3: Compactness argument for `x_k = (1 + ε_k)⁻¹ • γ_k(θ) ∈ K`
  let x : ℕ → R3 := fun k => (1 + ε k)⁻¹ • radialShadowCurve (P k).carrier w.1 e1 e2 θ
  have hxK : ∀ k, x k ∈ K := fun k => by
    have hwPk : w ∈ segmentFreeSet (P k).carrier :=
      (goodDirs_isOpen_and_measure_one (P k)).2.2 (hwP k)
    have hspec := radialShadowCurve_spec (P k).carrier_isConvexBody (P k).zero_mem_interior
      hwPk horth
    have hfr : radialShadowCurve (P k).carrier w.1 e1 e2 θ ∈ frontier (P k).carrier :=
      (hspec.2.2.1 θ).1.1
    have hmemP : radialShadowCurve (P k).carrier w.1 e1 e2 θ ∈ (P k).carrier := by
      rw [convexBody_frontier_eq (P k).carrier_isConvexBody] at hfr
      exact hfr.1
    exact hPsub k _ hmemP
  have hspecK := radialShadowCurve_spec hK h0 hwK horth
  have hx_lim : Tendsto x atTop (𝓝 (radialShadowCurve K w.1 e1 e2 θ)) := by
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨δ, hδ, hfreq⟩ := hnot
    have hchoose : ∀ n : ℕ, ∃ m ≥ n, δ ≤ dist (x m) (radialShadowCurve K w.1 e1 e2 θ) := hfreq
    -- Build a strictly increasing subsequence `φ` staying at distance ≥ δ from `γ(θ)`
    let next : ℕ → ℕ := fun n => Classical.choose (hchoose n)
    have hnext_ge : ∀ n, n ≤ next n := fun n => (Classical.choose_spec (hchoose n)).1
    have hnext_dist : ∀ n, δ ≤ dist (x (next n)) (radialShadowCurve K w.1 e1 e2 θ) :=
      fun n => (Classical.choose_spec (hchoose n)).2
    let φ : ℕ → ℕ := fun j => Nat.rec (next 0) (fun _ prev => next (prev + 1)) j
    have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun j =>
      Nat.lt_of_succ_le (hnext_ge (φ j + 1))
    have hφ_dist : ∀ j, δ ≤ dist (x (φ j)) (radialShadowCurve K w.1 e1 e2 θ) := fun j => by
      cases j with
      | zero => exact hnext_dist 0
      | succ j => exact hnext_dist (φ j + 1)
    obtain ⟨a, haK, ψ, hψ_strict, ha_lim⟩ := hK.isCompact.tendsto_subseq (fun j => hxK (φ j))
    let σ : ℕ → ℕ := φ ∘ ψ
    have hσ_tendsto : Tendsto σ atTop atTop := (hφ_strict.comp hψ_strict).tendsto_atTop
    have hγσ_lim : Tendsto (fun j => radialShadowCurve (P (σ j)).carrier w.1 e1 e2 θ) atTop (𝓝 a) := by
      have heq : (fun j => radialShadowCurve (P (σ j)).carrier w.1 e1 e2 θ) =
          fun j => (1 + ε (σ j)) • x (σ j) := by
        funext j
        dsimp only [x]
        rw [smul_smul, mul_inv_cancel₀ (h1ε_pos (σ j)).ne', one_smul]
      rw [heq]
      simpa [σ] using (h1ε_lim.comp hσ_tendsto).smul ha_lim
    have hpi_a : Tendsto (fun j => piW w.1 (radialShadowCurve (P (σ j)).carrier w.1 e1 e2 θ)) atTop
        (𝓝 (piW w.1 a)) :=
      (piW w.1).continuous.continuousAt.tendsto.comp hγσ_lim
    have hpi_z : Tendsto (fun j => piW w.1 (radialShadowCurve (P (σ j)).carrier w.1 e1 e2 θ)) atTop
        (𝓝 (radialShadowProj K w.1 e1 e2 θ)) :=
      hproj_lim.comp hσ_tendsto
    have hpi_eq : piW w.1 a = radialShadowProj K w.1 e1 e2 θ := tendsto_nhds_unique hpi_a hpi_z
    have hγ_memK : radialShadowCurve K w.1 e1 e2 θ ∈ K := by
      have hfr := (hspecK.2.2.1 θ).1.1
      rw [convexBody_frontier_eq hK] at hfr
      exact hfr.1
    have huniq := shadowBoundary_fiber_unique hK hwK (hspecK.2.2.2.2 θ)
    have ha_eq : a = radialShadowCurve K w.1 e1 e2 θ :=
      huniq.unique ⟨haK, hpi_eq⟩ ⟨hγ_memK, (hspecK.2.2.1 θ).2⟩
    rw [ha_eq] at ha_lim
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ha_lim) δ hδ
    have hlt : dist (x (φ (ψ N))) (radialShadowCurve K w.1 e1 e2 θ) < δ := hN N le_rfl
    linarith [hφ_dist (ψ N)]
  have hγ_eq : (fun k => radialShadowCurve (P k).carrier w.1 e1 e2 θ) =
      fun k => (1 + ε k) • x k := by
    funext k
    dsimp only [x]
    rw [smul_smul, mul_inv_cancel₀ (h1ε_pos k).ne', one_smul]
  rw [hγ_eq]
  simpa using h1ε_lim.smul hx_lim

/-! ### Theorem 6.5: Existence of a short shadow boundary -/

/-- **Theorem 6.5**: If `K ⊂ ℝ³` is a convex body with `0 ∈ int(K)`, `B³ ⊆ S = ½(K - K)`,
and `∫_{S²} h_S dσ̃ < 3 / 2`, then there exists a segment-free direction `w* ∈ S(K)` and
an orthonormal pair `(e1, e2)` in `w*⊥` such that the radial shadow-boundary curve `γ_{w*}`
satisfies `0 < L_S(γ_{w*}|_{[0, 2π]}) < 12`. -/
theorem exists_short_shadow_boundary
    {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K)
    (hB : Metric.closedBall (0 : R3) 1 ⊆ halvedDiff K)
    (hmean : ∫ u : S2, supportFn (halvedDiff K) u.1 ∂σSphere < 3 / 2) :
    ∃ (w : S2) (e1 e2 : Perp w.1),
      w ∈ segmentFreeSet K ∧
      IsOrthonormalPair e1 e2 ∧
      0 < curveVar (halvedDiff K) (radialShadowCurve K w.1 e1 e2) 0 (2 * Real.pi) ∧
      curveVar (halvedDiff K) (radialShadowCurve K w.1 e1 e2) 0 (2 * Real.pi) < 12 := by
  have : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : R3) 1)
  let S : Set R3 := halvedDiff K
  have hS : IsConvexBody S := halvedDiff_isConvexBody hK
  have hS0 : (0 : R3) ∈ interior S := zero_mem_interior_halvedDiff hK
  have hSsym : ∀ x, x ∈ S ↔ -x ∈ S := halvedDiff_symm K
  let ε : ℕ → ℝ := fun k => (1 : ℝ) / ((k : ℝ) + 1)
  have hε_pos : ∀ k, 0 < ε k := fun k => by dsimp only [ε]; positivity
  have h1ε_pos : ∀ k, 0 < 1 + ε k := fun k => by linarith [hε_pos k]
  -- Step 1: Choose outer irredundant polytopes `P k` via Lemma 6.2
  have hexP : ∀ k : ℕ, ∃ P : IrredundantPolytope,
      K ⊆ P.carrier ∧ ∀ x ∈ P.carrier, (1 + ε k)⁻¹ • x ∈ K :=
    fun k => exists_outer_irredundant_polytope hK h0 (hε_pos k)
  choose P hKsub hPsub using hexP
  -- Step 2: Full-measure set `Ω = S(K) ∩ ⋂_k G(P_k)`
  let Ω : Set S2 := segmentFreeSet K ∩ ⋂ k : ℕ, (P k).goodDirs
  have hΩ_compl_zero : σSphere Ωᶜ = 0 := by
    have hcompl : Ωᶜ = (segmentFreeSet K)ᶜ ∪ ⋃ k : ℕ, ((P k).goodDirs)ᶜ := by
      simp only [Ω, compl_inter, compl_iInter]
    rw [hcompl]
    have hsf_meas := (segmentFreeSet_measurable_and_measure_one hK).1
    have hsf_one := (segmentFreeSet_measurable_and_measure_one hK).2
    have hsf_compl : σSphere (segmentFreeSet K)ᶜ = 0 := by
      have hsum : σSphere (segmentFreeSet K) + σSphere (segmentFreeSet K)ᶜ = 1 := by
        rw [measure_add_measure_compl hsf_meas, measure_univ]
      rw [hsf_one] at hsum
      by_contra hne
      have hgt : (1 : ℝ≥0∞) < 1 + σSphere (segmentFreeSet K)ᶜ :=
        ENNReal.lt_add_right ENNReal.one_ne_top hne
      rw [hsum] at hgt
      exact lt_irrefl 1 hgt
    refine measure_union_null hsf_compl (measure_iUnion_null fun k => ?_)
    have hg_open := (goodDirs_isOpen_and_measure_one (P k)).1
    have hg_one := (goodDirs_isOpen_and_measure_one (P k)).2.1
    have hsum : σSphere (P k).goodDirs + σSphere ((P k).goodDirs)ᶜ = 1 := by
      rw [measure_add_measure_compl hg_open.measurableSet, measure_univ]
    rw [hg_one] at hsum
    by_contra hne
    have hgt : (1 : ℝ≥0∞) < 1 + σSphere ((P k).goodDirs)ᶜ :=
      ENNReal.lt_add_right ENNReal.one_ne_top hne
    rw [hsum] at hgt
    exact lt_irrefl 1 hgt
  -- Step 3: Integral upper bound for `F k w = ENNReal.ofReal (polytopeShadowVar (P k) S w)`
  let I_S : ℝ := ∫ u : S2, supportFn S u.1 ∂σSphere
  have hIS_lt : 8 * I_S < 12 := by linarith
  have hIS_nonneg : 0 ≤ I_S := by
    refine integral_nonneg fun u => ?_
    have h0S : (0 : R3) ∈ S := interior_subset hS0
    have := inner_le_supportFn hS.isCompact h0S u.1
    rwa [inner_zero_left] at this
  have hS_cont : Continuous (fun u : S2 => supportFn S u.1) :=
    (supportFn_continuous hS.isCompact hS.nonempty).comp continuous_subtype_val
  have hS_int : Integrable (fun u : S2 => supportFn S u.1) σSphere :=
    hS_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let F : ℕ → S2 → ℝ≥0∞ := fun k w => ENNReal.ofReal (polytopeShadowVar (P k) S w)
  have hF_meas : ∀ k, Measurable (F k) := fun k =>
    ENNReal.continuous_ofReal.measurable.comp (polytopeShadowVar_measurable (P k) S)
  have hF_lint : ∀ k, ∫⁻ w : S2, F k w ∂σSphere ≤
      ENNReal.ofReal ((1 + ε k) ^ 2 * (8 * I_S)) := by
    intro k
    rw [polytope_avg_shadow_length (P k) S]
    apply ENNReal.ofReal_le_ofReal
    obtain ⟨hg_le, hsupp_le⟩ := outer_polytope_comparisons hK hB (hε_pos k) (hKsub k) (hPsub k)
    have hsum_le : (1 / Real.pi) * ∑ e ∈ (P k).edgeFinset,
        gauge S ((P k).edgeQ e - (P k).edgeP e) * (P k).dihedralAngle e.1 e.2 ≤
        (1 + ε k) * ((1 / Real.pi) * ∑ e ∈ (P k).edgeFinset,
          ‖(P k).edgeQ e - (P k).edgeP e‖ * (P k).dihedralAngle e.1 e.2) := by
      have hpi_nn : (0 : ℝ) ≤ 1 / Real.pi := by positivity
      calc (1 / Real.pi) * ∑ e ∈ (P k).edgeFinset,
              gauge S ((P k).edgeQ e - (P k).edgeP e) * (P k).dihedralAngle e.1 e.2
          ≤ (1 / Real.pi) * ∑ e ∈ (P k).edgeFinset,
              ((1 + ε k) * ‖(P k).edgeQ e - (P k).edgeP e‖) * (P k).dihedralAngle e.1 e.2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => ?_) hpi_nn
            exact mul_le_mul_of_nonneg_right (hg_le _) (Real.arccos_nonneg _)
        _ = (1 + ε k) * ((1 / Real.pi) * ∑ e ∈ (P k).edgeFinset,
              ‖(P k).edgeQ e - (P k).edgeP e‖ * (P k).dihedralAngle e.1 e.2) := by
            simp_rw [mul_assoc, ← Finset.mul_sum]
            ring
    have hSP_body : IsConvexBody (halvedDiff (P k).carrier) :=
      halvedDiff_isConvexBody (P k).carrier_isConvexBody
    have hSP_cont : Continuous (fun u : S2 => supportFn (halvedDiff (P k).carrier) u.1) :=
      (supportFn_continuous hSP_body.isCompact hSP_body.nonempty).comp continuous_subtype_val
    have hSP_int : Integrable (fun u : S2 => supportFn (halvedDiff (P k).carrier) u.1) σSphere :=
      hSP_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_le : ∫ u : S2, supportFn (halvedDiff (P k).carrier) u.1 ∂σSphere ≤
        (1 + ε k) * I_S := by
      calc ∫ u : S2, supportFn (halvedDiff (P k).carrier) u.1 ∂σSphere
          ≤ ∫ u : S2, (1 + ε k) * supportFn S u.1 ∂σSphere :=
            integral_mono hSP_int (hS_int.const_mul (1 + ε k)) fun u => hsupp_le u.1
        _ = (1 + ε k) * I_S := integral_const_mul (1 + ε k) _
    calc (1 / Real.pi) * ∑ e ∈ (P k).edgeFinset,
            gauge S ((P k).edgeQ e - (P k).edgeP e) * (P k).dihedralAngle e.1 e.2
        ≤ (1 + ε k) * ((1 / Real.pi) * ∑ e ∈ (P k).edgeFinset,
            ‖(P k).edgeQ e - (P k).edgeP e‖ * (P k).dihedralAngle e.1 e.2) := hsum_le
      _ = (1 + ε k) * (8 * ∫ u : S2, supportFn (halvedDiff (P k).carrier) u.1 ∂σSphere) := by
            rw [polytope_euclid_meanWidth_identity (P k)]
      _ ≤ (1 + ε k) * (8 * ((1 + ε k) * I_S)) := by
            have h8 : (0 : ℝ) ≤ 8 := by norm_num
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_le h8) (h1ε_pos k).le
      _ = (1 + ε k) ^ 2 * (8 * I_S) := by ring
  -- Step 4: Fatou's lemma gives `w* ∈ Ω` with `liminf_k F k w* < M < 12`
  have hfatou : ∫⁻ w : S2, Filter.liminf (fun k => F k w) atTop ∂σSphere ≤
      ENNReal.ofReal (8 * I_S) := by
    have h1 : ∫⁻ w : S2, Filter.liminf (fun k => F k w) atTop ∂σSphere ≤
        Filter.liminf (fun k => ∫⁻ w : S2, F k w ∂σSphere) atTop :=
      lintegral_liminf_le hF_meas
    have hlim_rhs : Tendsto (fun k => ENNReal.ofReal ((1 + ε k) ^ 2 * (8 * I_S))) atTop
        (𝓝 (ENNReal.ofReal (8 * I_S))) := by
      have hreal : Tendsto (fun k => (1 + ε k) ^ 2 * (8 * I_S)) atTop (𝓝 (8 * I_S)) := by
        have hε_lim : Tendsto ε atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
        have h1ε_lim : Tendsto (fun k => 1 + ε k) atTop (𝓝 (1 : ℝ)) := by
          simpa using tendsto_const_nhds.add hε_lim
        simpa using (h1ε_lim.pow 2).mul_const (8 * I_S)
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
    have h2 : Filter.liminf (fun k => ∫⁻ w : S2, F k w ∂σSphere) atTop ≤
        ENNReal.ofReal (8 * I_S) := by
      rw [← hlim_rhs.liminf_eq]
      exact Filter.liminf_le_liminf (Eventually.of_forall hF_lint)
    exact h1.trans h2
  let M : ℝ := (8 * I_S + 12) / 2
  have hM_gt : 8 * I_S < M := by dsimp only [M]; linarith
  have hM_lt : M < 12 := by dsimp only [M]; linarith
  have hM_pos : 0 < M := by linarith
  have hex_w : ∃ w ∈ Ω, Filter.liminf (fun k => F k w) atTop < ENNReal.ofReal M := by
    by_contra hno
    push Not at hno
    have hae : ∀ᵐ w ∂σSphere, ENNReal.ofReal M ≤ Filter.liminf (fun k => F k w) atTop := by
      have haeΩ : ∀ᵐ w ∂σSphere, w ∈ Ω := by
        rw [ae_iff]
        exact hΩ_compl_zero
      filter_upwards [haeΩ] with w hw
      exact hno w hw
    have hle : ENNReal.ofReal M ≤ ∫⁻ w : S2, Filter.liminf (fun k => F k w) atTop ∂σSphere := by
      calc ENNReal.ofReal M = ∫⁻ _ : S2, ENNReal.ofReal M ∂σSphere := by
            rw [lintegral_const, measure_univ, mul_one]
        _ ≤ ∫⁻ w : S2, Filter.liminf (fun k => F k w) atTop ∂σSphere := lintegral_mono_ae hae
    have hlt : ENNReal.ofReal (8 * I_S) < ENNReal.ofReal M :=
      (ENNReal.ofReal_lt_ofReal_iff hM_pos).mpr hM_gt
    exact (lt_of_le_of_lt (hle.trans hfatou) hlt).false
  obtain ⟨w, hwΩ, hw_liminf⟩ := hex_w
  have hwK : w ∈ segmentFreeSet K := hwΩ.1
  have hwP : ∀ k, w ∈ (P k).goodDirs := fun k => (mem_iInter.mp hwΩ.2) k
  -- Step 5: Pick orthonormal pair `(e1, e2)` in `Perp w.1` and apply `curveVar_le_liminf`
  obtain ⟨e1, e2, horth⟩ := exists_orthonormalPair_perp w
  refine ⟨w, e1, e2, hwK, horth, ?_, ?_⟩
  · -- Lower bound: `0 < curveVar S γ 0 (2π)` via the single chord `[0, π]`
    let γ : ℝ → R3 := radialShadowCurve K w.1 e1 e2
    have hspec := radialShadowCurve_spec hK h0 hwK horth
    let D : Set (Perp w.1) := piW w.1 '' K
    have hDcomp : IsCompact D := hK.isCompact.image (piW w.1).continuous
    have h0D : (0 : Perp w.1) ∈ interior D := by
      rw [← piW_image_interior hK w]
      exact ⟨0, h0, map_zero _⟩
    have hDabs : Absorbent ℝ D := absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp h0D)
    have hgauge_pos : ∀ z : Perp w.1, ‖z‖ = 1 → 0 < gauge D z := fun z hz => by
      obtain ⟨R₀, hR₀⟩ := hDcomp.isBounded.subset_closedBall (0 : Perp w.1)
      let R : ℝ := max R₀ 1
      have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hlb : ‖z‖ / R ≤ gauge D z :=
        le_gauge_of_subset_closedBall hDabs hR_pos.le
          (hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _)))
      rw [hz] at hlb
      exact lt_of_lt_of_le (div_pos one_pos hR_pos) hlb
    have hg1 : 0 < gauge D e1 := hgauge_pos e1 horth.1
    have hg2 : 0 < gauge D (-e1) := hgauge_pos (-e1) (by rw [norm_neg]; exact horth.1)
    have hdiff_ne : γ Real.pi - γ 0 ≠ 0 := by
      intro h0eq
      have hpi0 : piW w.1 (γ Real.pi) - piW w.1 (γ 0) = 0 := by
        rw [← map_sub, h0eq, map_zero]
      rw [(hspec.2.2.1 Real.pi).2, (hspec.2.2.1 0).2] at hpi0
      simp only [radialShadowProj, uVec, Real.cos_pi, Real.sin_pi, Real.cos_zero, Real.sin_zero,
        zero_smul, add_zero, one_smul, neg_smul] at hpi0
      have hcomb : -(((gauge D (-e1))⁻¹ + (gauge D e1)⁻¹) • e1) = 0 := by
        rw [add_smul, neg_add]
        simpa [sub_eq_add_neg] using hpi0
      have hsum_pos : 0 < (gauge D (-e1))⁻¹ + (gauge D e1)⁻¹ :=
        add_pos (inv_pos.mpr hg2) (inv_pos.mpr hg1)
      have he1_ne : e1 ≠ 0 := fun h => by have := horth.1; rw [h, norm_zero] at this; norm_num at this
      have hsc_ne : -((gauge D (-e1))⁻¹ + (gauge D e1)⁻¹) ≠ 0 := neg_ne_zero.mpr hsum_pos.ne'
      rw [← neg_smul] at hcomb
      exact (smul_ne_zero hsc_ne he1_ne) hcomb
    have hgS_pos : 0 < gauge S (γ Real.pi - γ 0) := gauge_halvedDiff_pos hK hdiff_ne
    let t : Fin 2 → ℝ := ![0, Real.pi]
    have ht_mono : Monotone t := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [t, Real.pi_pos.le] at hij ⊢
    have ht_mem : ∀ i : Fin 2, t i ∈ Set.Icc 0 (2 * Real.pi) := fun i => by
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, t, Matrix.cons_val_zero, Set.mem_Icc]
        exact ⟨le_rfl, by positivity⟩
      · simp only [Fin.mk_one, Fin.isValue, t, Matrix.cons_val_one, Matrix.cons_val_zero, Set.mem_Icc]
        exact ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
    have hstep := curveVar_sum_le S γ ht_mono ht_mem
    simp only [Fin.sum_univ_one, Fin.succ_zero_eq_one, Fin.castSucc_zero, t,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hstep
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hgS_pos) hstep
  · -- Upper bound: `curveVar S γ 0 (2π) ≤ liminf_k curveVar S γ_k 0 (2π) < M < 12`
    have hconv : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        Tendsto (fun k => radialShadowCurve (P k).carrier w.1 e1 e2 θ) atTop
          (𝓝 (radialShadowCurve K w.1 e1 e2 θ)) :=
      fun θ _ => radialShadowCurve_tendsto_of_outer_polytopes hK h0 hKsub hPsub hwK hwP horth θ
    have hlsc := curveVar_le_liminf hS hS0 hconv
    have hvar_eq : (fun k => curveVar S (radialShadowCurve (P k).carrier w.1 e1 e2) 0 (2 * Real.pi)) =
        fun k => F k w := by
      funext k
      exact polytope_shadowCurve_var (P k) (hwP k) horth hS hS0 hSsym
    rw [hvar_eq] at hlsc
    have h12 : (12 : ℝ≥0∞) = ENNReal.ofReal 12 := by norm_num
    rw [h12]
    exact lt_of_le_of_lt hlsc (hw_liminf.trans ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hM_lt))

/-! ### Theorem 1.1: Hadwiger's covering conjecture in three dimensions -/

/-- **Theorem 1.1**: Every convex body `K ⊂ ℝ³` can be covered by 8 smaller positive homothetic
copies of itself with a single uniform ratio `r ∈ (0, 1)`. -/
theorem hadwiger_covering_3d_main {K : Set R3} (hK : IsConvexBody K) :
    ∃ (r : ℝ), 0 < r ∧ r < 1 ∧
      ∃ (v : Fin 8 → R3),
        K ⊆ ⋃ i : Fin 8, (fun x => r • x + v i) '' K := by
  by_cases hP : IsParallelepiped K
  · exact parallelepiped_covered_by_eight hP
  · -- Normalize via John's position (Theorem 5.3)
    obtain ⟨M, p₀, hK', h0', hhd, hB', _, hmean'⟩ := meanWidth_john_strict_lt hK hP
    let K' : Set R3 := M.symm '' ((fun x => x - p₀) '' K)
    change IsConvexBody K' at hK'
    change (0 : R3) ∈ interior K' at h0'
    rw [← hhd] at hB' hmean'
    -- Theorem 6.5: find a segment-free direction `w*` with shadow-boundary length in `(0, 12)`
    obtain ⟨w, e1, e2, hw, horth, hlen_pos, hlen_lt12⟩ :=
      exists_short_shadow_boundary hK' h0' hB' hmean'
    let S : Set R3 := halvedDiff K'
    have hS : IsConvexBody S := halvedDiff_isConvexBody hK'
    have hS0 : (0 : R3) ∈ interior S := zero_mem_interior_halvedDiff hK'
    let γ : ℝ → R3 := radialShadowCurve K' w.1 e1 e2
    have hspec := radialShadowCurve_spec hK' h0' hw horth
    have hγ_cont : Continuous γ := hspec.1
    have hγ_img : γ '' Set.Icc 0 (2 * Real.pi) = shadowBoundary K' w.1 := hspec.2.1
    have hγ_sb : ∀ θ, γ θ ∈ shadowBoundary K' w.1 := fun θ => (hspec.2.2.1 θ).1
    have hfin : curveVar S γ 0 (2 * Real.pi) < ⊤ :=
      hlen_lt12.trans (by norm_num : (12 : ℝ≥0∞) < ⊤)
    let V : ℝ → ℝ := fun θ => (curveVar S γ 0 θ).toReal
    let L : ℝ := V (2 * Real.pi)
    have hV0 : V 0 = 0 := by simp [V, curveVar_self]
    have hL_eq : ENNReal.ofReal L = curveVar S γ 0 (2 * Real.pi) :=
      ENNReal.ofReal_toReal hfin.ne
    have hL_pos : 0 < L := by
      by_contra hle
      push Not at hle
      have h0eq : curveVar S γ 0 (2 * Real.pi) = 0 := by
        rw [← hL_eq, ENNReal.ofReal_eq_zero.mpr hle]
      exact hlen_pos.ne' h0eq
    have hL_lt12 : L < 12 := by
      have h12 : (12 : ℝ≥0∞) = ENNReal.ofReal 12 := by norm_num
      rw [← hL_eq, h12] at hlen_lt12
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp hlen_lt12
    obtain ⟨hV_cont, hV_mono⟩ := curveVar_continuousOn hS hS0 hγ_cont.continuousOn hfin
    -- Split `[0, 2π]` into 6 arcs of equal `S`-length `L / 6 < 2` via IVT
    have h2pi_nonneg : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    have hex_s : ∀ i : Fin 7, ∃ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        V t = (i.val : ℝ) * L / 6 ∧ (i.val = 0 → t = 0) ∧ (i.val = 6 → t = 2 * Real.pi) := by
      intro i
      by_cases hi0 : i.val = 0
      · exact ⟨0, ⟨le_rfl, h2pi_nonneg⟩, by simp [hi0, hV0], fun _ => rfl, fun h => by omega⟩
      · by_cases hi6 : i.val = 6
        · refine ⟨2 * Real.pi, ⟨h2pi_nonneg, le_rfl⟩, ?_, fun h => by omega, fun _ => rfl⟩
          simp only [hi6, Nat.cast_ofNat]
          dsimp only [L]
          ring
        · have hy_mem : (i.val : ℝ) * L / 6 ∈ Set.Icc (V 0) (V (2 * Real.pi)) := by
            rw [hV0]
            have hi_le : (i.val : ℝ) ≤ 6 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
            exact ⟨by positivity, by nlinarith⟩
          obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc h2pi_nonneg hV_cont hy_mem
          exact ⟨t, ht_mem, ht_eq, fun h => absurd h hi0, fun h => absurd h hi6⟩
    choose s hs_mem hs_val hs0 hs6 using hex_s
    have hs_zero : s 0 = 0 := hs0 0 rfl
    have hs_six : s ⟨6, by decide⟩ = 2 * Real.pi := hs6 ⟨6, by decide⟩ rfl
    have hs_strict : ∀ i : Fin 6, s i.castSucc < s i.succ := by
      intro i
      by_contra hle
      push Not at hle
      have hVm : V (s i.succ) ≤ V (s i.castSucc) :=
        hV_mono (hs_mem i.succ) (hs_mem i.castSucc) hle
      rw [hs_val i.succ, hs_val i.castSucc] at hVm
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one] at hVm
      linarith
    -- Illuminate each of the 6 arcs via Lemma 3.4
    have hillum_arc : ∀ i : Fin 6,
        ∃ u : R3, ∀ θ ∈ Set.Icc (s i.castSucc) (s i.succ), Illuminates K' u (γ θ) := by
      intro i
      have hvar_lt2 : curveVar S γ (s i.castSucc) (s i.succ) < 2 := by
        have hadd := curveVar_add hS hS0 γ (hs_mem i.castSucc).1 (hs_strict i).le
        have hfin_left : curveVar S γ 0 (s i.castSucc) ≠ ⊤ :=
          ((curveVar_mono_subinterval S γ le_rfl (hs_mem i.castSucc).2).trans_lt hfin).ne
        have hfin_mid : curveVar S γ (s i.castSucc) (s i.succ) ≠ ⊤ :=
          ((curveVar_mono_subinterval S γ (hs_mem i.castSucc).1 (hs_mem i.succ).2).trans_lt hfin).ne
        have hdiff : (curveVar S γ (s i.castSucc) (s i.succ)).toReal = L / 6 := by
          have h1 : V (s i.succ) = V (s i.castSucc) + (curveVar S γ (s i.castSucc) (s i.succ)).toReal := by
            dsimp only [V]
            rw [hadd, ENNReal.toReal_add hfin_left hfin_mid]
          rw [hs_val i.succ, hs_val i.castSucc] at h1
          simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one] at h1
          linarith
        have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
        rw [← ENNReal.ofReal_toReal hfin_mid, hdiff, h2]
        exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by linarith)
      exact illuminate_short_curve hK' h0' (hs_strict i) hγ_cont.continuousOn
        (fun θ _ => (hγ_sb θ).1) hvar_lt2
    choose u_arc hu_arc using hillum_arc
    -- Combine the 6 arc directions with `±w*` to illuminate all of `∂K'`
    let u : Fin 8 → R3 := fun j =>
      if h : j.val < 6 then u_arc ⟨j.val, h⟩
      else if j.val = 6 then w.1
      else -w.1
    have hillum_all : IlluminatesBoundary K' u := by
      intro x hx_fr
      by_cases hxsb : x ∈ shadowBoundary K' w.1
      · rw [← hγ_img] at hxsb
        obtain ⟨θ, hθ_mem, rfl⟩ := hxsb
        have hex_i : ∃ i : Fin 6, θ ∈ Set.Icc (s i.castSucc) (s i.succ) := by
          by_cases h1 : θ ≤ s ⟨1, by decide⟩
          · exact ⟨⟨0, by decide⟩, hs_zero ▸ hθ_mem.1, h1⟩
          · by_cases h2 : θ ≤ s ⟨2, by decide⟩
            · exact ⟨⟨1, by decide⟩, le_of_not_ge h1, h2⟩
            · by_cases h3 : θ ≤ s ⟨3, by decide⟩
              · exact ⟨⟨2, by decide⟩, le_of_not_ge h2, h3⟩
              · by_cases h4 : θ ≤ s ⟨4, by decide⟩
                · exact ⟨⟨3, by decide⟩, le_of_not_ge h3, h4⟩
                · by_cases h5 : θ ≤ s ⟨5, by decide⟩
                  · exact ⟨⟨4, by decide⟩, le_of_not_ge h4, h5⟩
                  · exact ⟨⟨5, by decide⟩, le_of_not_ge h5, hs_six ▸ hθ_mem.2⟩
        obtain ⟨i, hi_mem⟩ := hex_i
        refine ⟨⟨i.val, by omega⟩, ?_⟩
        have hu_eq : u ⟨i.val, by omega⟩ = u_arc i := by
          simp only [u, i.isLt, ↓reduceDIte]
        rw [hu_eq]
        exact hu_arc i θ hi_mem
      · rcases illuminate_outside_shadowBoundary hK' w ⟨hx_fr, hxsb⟩ with hw_pos | hw_neg
        · refine ⟨⟨6, by decide⟩, ?_⟩
          simpa [u] using hw_pos
        · refine ⟨⟨7, by decide⟩, ?_⟩
          simpa [u] using hw_neg
    -- Convert illumination to homothet covering (Proposition 2.14) and undo affine normalization (Lemma 2.15)
    have hcov_K' := covering_of_illuminatesBoundary hK' (by norm_num : 0 < 8) hillum_all
    have hK'_aff : K' = (fun x => M.symm x + (-M.symm p₀)) '' K :=
      john_normalize_eq_affine K M p₀
    rw [hK'_aff] at hcov_K'
    exact covering_affine_invariant M.symm (-M.symm p₀) hcov_K'

end

end Hadwiger3D
