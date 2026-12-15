import Solution.SegmentFree.ShadowBoundary

open Set Metric Topology MeasureTheory
open scoped ENNReal

namespace Hadwiger3D

open SegmentFreeAux

noncomputable section

section Lemma42

/-- Antipodal map on `S²`. -/
private def negS2 (u : S2) : S2 :=
  ⟨-u.1, mem_sphere_zero_iff_norm.mpr (by rw [norm_neg]; exact mem_sphere_zero_iff_norm.mp u.2)⟩

/-- Subinterval covering `[a, b]` by `N + 1` equal intervals. -/
private lemma mem_subinterval_of_mem_Icc {a b t : ℝ} (hab : a < b) (ht : t ∈ Set.Icc a b) (N : ℕ) :
    ∃ k : Fin (N + 1),
      a + (k : ℝ) * ((b - a) / ((N : ℝ) + 1)) ≤ t ∧
      t ≤ a + ((k : ℝ) + 1) * ((b - a) / ((N : ℝ) + 1)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  let h : ℝ := (b - a) / ((N : ℝ) + 1)
  have hh : 0 < h := div_pos (sub_pos.mpr hab) hNpos
  by_cases htb : t = b
  · refine ⟨⟨N, Nat.lt_succ_self N⟩, ?_, ?_⟩
    · have h1 : ((N : ℝ) + 1) * h = b - a := mul_div_cancel₀ (b - a) hNpos.ne'
      nlinarith
    · have h1 : ((N : ℝ) + 1) * h = b - a := mul_div_cancel₀ (b - a) hNpos.ne'
      linarith
  · have hlt : t < b := lt_of_le_of_ne ht.2 htb
    let x : ℝ := (t - a) / h
    have hx0 : 0 ≤ x := div_nonneg (sub_nonneg.mpr ht.1) hh.le
    have hxN : x < (N : ℝ) + 1 := by
      rw [div_lt_iff₀ hh]
      have h1 : ((N : ℝ) + 1) * h = b - a := mul_div_cancel₀ (b - a) hNpos.ne'
      linarith
    let n : ℕ := ⌊x⌋₊
    have hn_le : (n : ℝ) ≤ x := Nat.floor_le hx0
    have hx_lt : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
    have hn_lt : n < N + 1 := by
      have : (n : ℝ) < ((N + 1 : ℕ) : ℝ) := by
        push_cast
        linarith
      exact Nat.cast_lt.mp this
    refine ⟨⟨n, hn_lt⟩, ?_, ?_⟩
    · have := (le_div_iff₀ hh).mp hn_le
      linarith
    · have := (div_lt_iff₀ hh).mp hx_lt
      linarith

/-- Lemma 4.2 (parameterized by spherical cap bound): Lipschitz image on `S²` (with antipodes)
    is contained in a Borel set of `σSphere`-measure `0`. -/
theorem lipschitz_sphere_measure_zero_of_cap
    (hcap : ∀ (u₀ : S2) (δ : ℝ), 0 ≤ δ → δ ≤ 2 →
      σSphere {u : S2 | dist u.1 u₀.1 ≤ δ} ≤ ENNReal.ofReal (δ ^ 2 / 4))
    {a b L : ℝ} (hab : a < b) (hL : 0 ≤ L) {T : Set ℝ} (hT : T ⊆ Set.Icc a b)
    {F : ℝ → S2} (hLip : ∀ t₁ ∈ T, ∀ t₂ ∈ T, dist (F t₁).1 (F t₂).1 ≤ L * |t₁ - t₂|) :
    ∃ B : Set S2, MeasurableSet B ∧
      {u : S2 | ∃ t ∈ T, u = F t ∨ u.1 = -(F t).1} ⊆ B ∧ σSphere B = 0 := by
  classical
  let h : ℕ → ℝ := fun N => (b - a) / ((N : ℝ) + 1)
  let J : (N : ℕ) → Fin (N + 1) → Set ℝ := fun N k =>
    Set.Icc (a + (k : ℝ) * h N) (a + ((k : ℝ) + 1) * h N)
  let δ : ℕ → ℝ := fun N => L * h N
  let cap : S2 → ℝ → Set S2 := fun u₀ r => {u : S2 | dist u.1 u₀.1 ≤ r}
  have hcap_meas : ∀ u₀ r, MeasurableSet (cap u₀ r) := fun u₀ r =>
    (isClosed_le ((continuous_subtype_val).dist continuous_const) continuous_const).measurableSet
  let piece : (N : ℕ) → Fin (N + 1) → Set S2 := fun N k =>
    if hne : (T ∩ J N k).Nonempty then
      cap (F hne.some) (δ N) ∪ cap (negS2 (F hne.some)) (δ N)
    else ∅
  let E : ℕ → Set S2 := fun N => ⋃ k : Fin (N + 1), piece N k
  let B : Set S2 := ⋂ N : ℕ, E N
  have hE_meas : ∀ N, MeasurableSet (E N) := fun N => by
    refine MeasurableSet.iUnion (fun k => ?_)
    dsimp only [piece]
    split_ifs
    · exact (hcap_meas _ _).union (hcap_meas _ _)
    · exact MeasurableSet.empty
  have hB_meas : MeasurableSet B := MeasurableSet.iInter hE_meas
  have hsub : {u : S2 | ∃ t ∈ T, u = F t ∨ u.1 = -(F t).1} ⊆ B := by
    rintro u ⟨t, htT, hu⟩
    rw [mem_iInter]
    intro N
    obtain ⟨k, hk1, hk2⟩ := mem_subinterval_of_mem_Icc hab (hT htT) N
    have htk : t ∈ T ∩ J N k := ⟨htT, hk1, hk2⟩
    have hne : (T ∩ J N k).Nonempty := ⟨t, htk⟩
    rw [mem_iUnion]
    refine ⟨k, ?_⟩
    dsimp only [piece]
    rw [dif_pos hne]
    have ht0T : hne.some ∈ T := hne.some_mem.1
    have ht0J : hne.some ∈ J N k := hne.some_mem.2
    have htdist : |t - hne.some| ≤ h N := by
      rw [abs_le]
      constructor <;> linarith [ht0J.1, ht0J.2]
    have hFdist : dist (F t).1 (F hne.some).1 ≤ δ N := by
      calc
        dist (F t).1 (F hne.some).1 ≤ L * |t - hne.some| := hLip t htT hne.some ht0T
        _ ≤ L * h N := mul_le_mul_of_nonneg_left htdist hL
    rcases hu with rfl | hneg
    · left; exact hFdist
    · right
      change dist u.1 (-(F hne.some).1) ≤ δ N
      rw [hneg, dist_neg_neg]
      exact hFdist
  have hB_zero : σSphere B = 0 := by
    have hle_bound : ∀ N : ℕ, δ N ≤ 2 →
        σSphere B ≤ ENNReal.ofReal (L ^ 2 * (b - a) ^ 2 / (2 * ((N : ℝ) + 1))) := by
      intro N hδ2
      have hδ0 : 0 ≤ δ N := mul_nonneg hL (div_nonneg (sub_nonneg.mpr hab.le) (by positivity))
      have hB_le : σSphere B ≤ σSphere (E N) := measure_mono (iInter_subset E N)
      have hE_le : σSphere (E N) ≤ ∑ k : Fin (N + 1), σSphere (piece N k) :=
        measure_iUnion_fintype_le σSphere (piece N)
      have hpiece_le : ∀ k : Fin (N + 1),
          σSphere (piece N k) ≤ ENNReal.ofReal ((δ N) ^ 2 / 4) + ENNReal.ofReal ((δ N) ^ 2 / 4) := by
        intro k
        dsimp only [piece]
        split_ifs with hne
        · exact (measure_union_le _ _).trans
            (add_le_add (hcap (F hne.some) (δ N) hδ0 hδ2)
              (hcap (negS2 (F hne.some)) (δ N) hδ0 hδ2))
        · simp
      have hsum_le : ∑ k : Fin (N + 1), σSphere (piece N k) ≤
          ∑ _k : Fin (N + 1), (ENNReal.ofReal ((δ N) ^ 2 / 4) + ENNReal.ofReal ((δ N) ^ 2 / 4)) :=
        Finset.sum_le_sum (fun k _ => hpiece_le k)
      have hcalc : ∑ _k : Fin (N + 1),
          (ENNReal.ofReal ((δ N) ^ 2 / 4) + ENNReal.ofReal ((δ N) ^ 2 / 4)) =
          ENNReal.ofReal (L ^ 2 * (b - a) ^ 2 / (2 * ((N : ℝ) + 1))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        rw [← ENNReal.ofReal_natCast (N + 1)]
        rw [← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        push_cast
        have hNne : ((N : ℝ) + 1) ≠ 0 := by positivity
        dsimp only [δ, h]
        field_simp
        ring
      exact hB_le.trans (hE_le.trans (hsum_le.trans hcalc.le))
    have htend : Filter.Tendsto
        (fun N : ℕ => ENNReal.ofReal (L ^ 2 * (b - a) ^ 2 / (2 * ((N : ℝ) + 1))))
        Filter.atTop (𝓝 0) := by
      have hreal : Filter.Tendsto
          (fun N : ℕ => L ^ 2 * (b - a) ^ 2 / (2 * ((N : ℝ) + 1)))
          Filter.atTop (𝓝 0) := by
        have h1 : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 1)) Filter.atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have h2 := h1.const_mul (L ^ 2 * (b - a) ^ 2 / 2)
        simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h2
      have hcomp : Filter.Tendsto
          (fun N : ℕ => ENNReal.ofReal (L ^ 2 * (b - a) ^ 2 / (2 * ((N : ℝ) + 1))))
          Filter.atTop (𝓝 (ENNReal.ofReal 0)) :=
        (ENNReal.continuous_ofReal.tendsto 0).comp hreal
      rwa [ENNReal.ofReal_zero] at hcomp
    have hev : ∀ᶠ N : ℕ in Filter.atTop,
        σSphere B ≤ ENNReal.ofReal (L ^ 2 * (b - a) ^ 2 / (2 * ((N : ℝ) + 1))) := by
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (L * (b - a) / 2)
      filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
      apply hle_bound N
      dsimp only [δ, h]
      rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
      have hN' : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
      linarith
    exact nonpos_iff_eq_zero.mp (ge_of_tendsto htend hev)
  exact ⟨B, hB_meas, hsub, hB_zero⟩

/-- Direct outer-measure-0 corollary of Lemma 4.2. -/
theorem lipschitz_sphere_outer_measure_zero_of_cap
    (hcap : ∀ (u₀ : S2) (δ : ℝ), 0 ≤ δ → δ ≤ 2 →
      σSphere {u : S2 | dist u.1 u₀.1 ≤ δ} ≤ ENNReal.ofReal (δ ^ 2 / 4))
    {a b L : ℝ} (hab : a < b) (hL : 0 ≤ L) {T : Set ℝ} (hT : T ⊆ Set.Icc a b)
    {F : ℝ → S2} (hLip : ∀ t₁ ∈ T, ∀ t₂ ∈ T, dist (F t₁).1 (F t₂).1 ≤ L * |t₁ - t₂|) :
    σSphere {u : S2 | ∃ t ∈ T, u = F t ∨ u.1 = -(F t).1} = 0 := by
  rcases lipschitz_sphere_measure_zero_of_cap hcap hab hL hT hLip with ⟨B, _, hsub, hB0⟩
  exact measure_mono_null hsub hB0

end Lemma42

section Lemma43

/-- Exposed face of `K` with outward normal `n`. -/
def SegmentFreeAux.exposedFace (K : Set R3) (n : R3) : Set R3 :=
  {x ∈ K | inner ℝ n x = supportFn K n}

/-- Unit outward normals of 2-dimensional exposed faces of `K`. -/
def flatFaceNormals (K : Set R3) : Set S2 :=
  {n : S2 | ∃ x₀ x₁ x₂ : R3,
    x₀ ∈ exposedFace K n.1 ∧ x₁ ∈ exposedFace K n.1 ∧ x₂ ∈ exposedFace K n.1 ∧
    AffineIndependent ℝ ![x₀, x₁, x₂]}

/-- Union `E_flat` of great circles orthogonal to 2D exposed face normals of `K`. -/
def flatFaceGreatCircles (K : Set R3) : Set S2 :=
  ⋃ n ∈ flatFaceNormals K, {u : S2 | inner ℝ n.1 u.1 = 0}

/-- Every point of an exposed face with nonzero normal lies in `frontier K`. -/
lemma SegmentFreeAux.exposedFace_subset_frontier {K : Set R3} (hcomp : IsCompact K) {n : R3} (hn : n ≠ 0) :
    exposedFace K n ⊆ frontier K := by
  rintro x ⟨hxK, hxval⟩
  rw [frontier_eq_diff_interior_of_isClosed hcomp.isClosed]
  refine ⟨hxK, fun hx_int => ?_⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx_int
  rcases hx_int with ⟨r, hr, hball⟩
  have hnn : 0 < ‖n‖ := norm_pos_iff.mpr hn
  let y : R3 := x + (r / (2 * ‖n‖)) • n
  have hyK : y ∈ K := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : y - x = (r / (2 * ‖n‖)) • n := by simp [y]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr (by positivity))]
    field_simp
    linarith
  have hle := inner_le_supportFn hcomp n hyK
  have hval : inner ℝ n y = supportFn K n + r * ‖n‖ / 2 := by
    simp only [y, inner_add_right, real_inner_smul_right, hxval, real_inner_self_eq_norm_sq]
    have hne : ‖n‖ ≠ 0 := hnn.ne'
    field_simp
  have hpos : 0 < r * ‖n‖ / 2 := by positivity
  linarith

/-- Every 2D exposed face contains a relative open ball inside `Perp n`. -/
private lemma exists_relBall_in_exposedFace {K : Set R3} (hK : IsConvexBody K)
    {n : S2} (hn : n ∈ flatFaceNormals K) :
    ∃ (x_c : R3) (δ : ℝ), 0 < δ ∧ x_c ∈ exposedFace K n.1 ∧
      ∀ v : Perp n.1, ‖v‖ < δ → x_c + (v : R3) ∈ exposedFace K n.1 := by
  rcases hn with ⟨x₀, x₁, x₂, hx₀, hx₁, hx₂, haff⟩
  have hn_ne : n.1 ≠ 0 := by
    intro h0
    have h1 : ‖n.1‖ = 1 := mem_sphere_zero_iff_norm.mp n.2
    rw [h0, norm_zero] at h1
    norm_num at h1
  let v₁ : R3 := x₁ - x₀
  let v₂ : R3 := x₂ - x₀
  have hv₁ : v₁ ∈ Perp n.1 := by
    intro a ha
    rw [Submodule.mem_span_singleton] at ha
    rcases ha with ⟨c, rfl⟩
    simp only [v₁, inner_sub_right, real_inner_smul_left, hx₁.2, hx₀.2, sub_self]
  have hv₂ : v₂ ∈ Perp n.1 := by
    intro a ha
    rw [Submodule.mem_span_singleton] at ha
    rcases ha with ⟨c, rfl⟩
    simp only [v₂, inner_sub_right, real_inner_smul_left, hx₂.2, hx₀.2, sub_self]
  let wvec : Fin 2 → Perp n.1 := ![⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩]
  have hli : LinearIndependent ℝ wvec := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg_val : g 0 • v₁ + g 1 • v₂ = 0 := by
      have h1 := congrArg Subtype.val hg
      rw [Fin.sum_univ_two] at h1
      simpa [wvec] using h1
    let c : Fin 3 → ℝ := ![-(g 0 + g 1), g 0, g 1]
    have hc_sum : ∑ i : Fin 3, c i = 0 := by
      rw [Fin.sum_univ_three]
      simp [c]
    have hc_comb : Finset.univ.weightedVSub ![x₀, x₁, x₂] c = 0 := by
      rw [Finset.weightedVSub_eq_linear_combination Finset.univ hc_sum, Fin.sum_univ_three]
      change -(g 0 + g 1) • x₀ + g 0 • x₁ + g 1 • x₂ = 0
      have heq : -(g 0 + g 1) • x₀ + g 0 • x₁ + g 1 • x₂ = g 0 • v₁ + g 1 • v₂ := by
        dsimp only [v₁, v₂]
        module
      rw [heq, hg_val]
    have hzero := haff Finset.univ c hc_sum hc_comb
    intro i
    fin_cases i
    · simpa [c] using hzero 1 (Finset.mem_univ _)
    · simpa [c] using hzero 2 (Finset.mem_univ _)
  have hfin : Module.finrank ℝ (Perp n.1) = 2 := finrank_perp_eq_two n
  let b : Module.Basis (Fin 2) ℝ (Perp n.1) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp [hfin])
  have hcont : Continuous b.equivFun := b.equivFun.toLinearMap.continuous_of_finiteDimensional
  have hcont0 := Metric.continuousAt_iff.mp (hcont.continuousAt (x := 0)) (1 / 6) (by norm_num)
  rcases hcont0 with ⟨δ, hδ, hball⟩
  let x_c : R3 := (1 / 3 : ℝ) • x₀ + (1 / 3 : ℝ) • x₁ + (1 / 3 : ℝ) • x₂
  have hcomb3 : ∀ (a b' c' : ℝ), 0 < a → 0 < b' → 0 < c' → a + b' + c' = 1 →
      a • x₀ + b' • x₁ + c' • x₂ ∈ exposedFace K n.1 := by
    intro a b' c' ha hb' hc' hsum
    have hbc : 0 < b' + c' := add_pos hb' hc'
    have hmid : (b' / (b' + c')) • x₁ + (c' / (b' + c')) • x₂ ∈ K :=
      hK.2.1 hx₁.1 hx₂.1 (div_nonneg hb'.le hbc.le) (div_nonneg hc'.le hbc.le) (by field_simp)
    have hpt : a • x₀ + (b' + c') • ((b' / (b' + c')) • x₁ + (c' / (b' + c')) • x₂) ∈ K :=
      hK.2.1 hx₀.1 hmid ha.le hbc.le (by linarith)
    have heq : a • x₀ + (b' + c') • ((b' / (b' + c')) • x₁ + (c' / (b' + c')) • x₂) =
        a • x₀ + b' • x₁ + c' • x₂ := by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hbc.ne', mul_div_cancel₀ _ hbc.ne',
        add_assoc]
    rw [heq] at hpt
    refine ⟨hpt, ?_⟩
    simp only [inner_add_right, real_inner_smul_right, hx₀.2, hx₁.2, hx₂.2]
    have : a * supportFn K n.1 + b' * supportFn K n.1 + c' * supportFn K n.1 =
        (a + b' + c') * supportFn K n.1 := by ring
    rw [this, hsum, one_mul]
  have hxc : x_c ∈ exposedFace K n.1 := hcomb3 (1/3) (1/3) (1/3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  refine ⟨x_c, δ, hδ, hxc, ?_⟩
  intro v hv
  have hdist : dist (b.equivFun v) (b.equivFun 0) < 1 / 6 :=
    hball (by simpa [dist_zero_right] using hv)
  rw [map_zero, dist_zero_right] at hdist
  let α₁ : ℝ := b.equivFun v 0
  let α₂ : ℝ := b.equivFun v 1
  have hα₁ : |α₁| < 1 / 6 := lt_of_le_of_lt (norm_le_pi_norm (b.equivFun v) 0) hdist
  have hα₂ : |α₂| < 1 / 6 := lt_of_le_of_lt (norm_le_pi_norm (b.equivFun v) 1) hdist
  rw [abs_lt] at hα₁ hα₂
  have hv_repr : (v : R3) = α₁ • v₁ + α₂ • v₂ := by
    have hsum := (b.sum_repr v).symm
    rw [Fin.sum_univ_two] at hsum
    have hval := congrArg Subtype.val hsum
    simpa [b, wvec, α₁, α₂] using hval
  have heq : x_c + (v : R3) =
      (1 / 3 - α₁ - α₂) • x₀ + (1 / 3 + α₁) • x₁ + (1 / 3 + α₂) • x₂ := by
    rw [hv_repr]
    dsimp only [x_c, v₁, v₂]
    module
  rw [heq]
  exact hcomb3 _ _ _ (by linarith) (by linarith) (by linarith) (by ring)

/-- Lemma 4.3, part 1: The set of unit normals of 2D exposed faces of a convex body is countable. -/
theorem flatFaceNormals_countable {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K) :
    (flatFaceNormals K).Countable := by
  have hcone_data : ∀ n : flatFaceNormals K,
      ∃ (C : Set R3), IsOpen C ∧ C.Nonempty ∧
        ∀ z ∈ C, ∃ (τ : ℝ) (δ' : ℝ), 0 < τ ∧ 0 < δ' ∧
          τ • z ∈ exposedFace K n.1.1 ∧
          ∀ v : Perp n.1.1, ‖v‖ < δ' → τ • z + (v : R3) ∈ K := by
    rintro ⟨n, hn⟩
    obtain ⟨x_c, δ, hδ, hxc, hrel⟩ := exists_relBall_in_exposedFace hK hn
    have hn_ne : n.1 ≠ 0 := by
      intro h0eq
      have h1 : ‖n.1‖ = 1 := mem_sphere_zero_iff_norm.mp n.2
      rw [h0eq, norm_zero] at h1
      norm_num at h1
    let β : ℝ := supportFn K n.1
    have hβ : 0 < β := supportFn_pos_of_zero_mem_interior hK.1 h0 hn_ne
    let U : Set R3 := {z : R3 | 0 < inner ℝ n.1 z}
    let C : Set R3 := {z : R3 | 0 < inner ℝ n.1 z ∧ ‖(β / inner ℝ n.1 z) • z - x_c‖ < δ}
    have hU_open : IsOpen U := isOpen_lt continuous_const (continuous_const.inner continuous_id)
    have hmap_cont : ContinuousOn (fun z : R3 => ‖(β / inner ℝ n.1 z) • z - x_c‖) U := by
      have hdiv : ContinuousOn (fun z : R3 => β / inner ℝ n.1 z) U :=
        ContinuousOn.div continuousOn_const (continuous_const.inner continuous_id).continuousOn
          (fun _ hz => ne_of_gt hz)
      exact ((hdiv.smul continuousOn_id).sub continuousOn_const).norm
    have hC_open : IsOpen C := by
      have heq : C = U ∩ (fun z : R3 => ‖(β / inner ℝ n.1 z) • z - x_c‖) ⁻¹' Set.Iio δ := by
        ext z; simp [C, U]
      rw [heq]
      exact hmap_cont.isOpen_inter_preimage hU_open isOpen_Iio
    have hC_ne : C.Nonempty := by
      refine ⟨x_c, ?_, ?_⟩
      · simpa [β, hxc.2] using hβ
      · simp [β, hxc.2, div_self hβ.ne', hδ]
    refine ⟨C, hC_open, hC_ne, ?_⟩
    rintro z ⟨hzpos, hzdist⟩
    let τ : ℝ := β / inner ℝ n.1 z
    have hτ : 0 < τ := div_pos hβ hzpos
    have hdiff_perp : τ • z - x_c ∈ Perp n.1 := by
      intro a ha
      rw [Submodule.mem_span_singleton] at ha
      rcases ha with ⟨c, rfl⟩
      simp only [inner_sub_right, real_inner_smul_left, real_inner_smul_right, hxc.2, τ, β]
      have hz_ne : inner ℝ n.1 z ≠ 0 := hzpos.ne'
      field_simp
      ring
    let d : Perp n.1 := ⟨τ • z - x_c, hdiff_perp⟩
    have hd_norm : ‖d‖ < δ := hzdist
    have htz_face : τ • z ∈ exposedFace K n.1 := by
      have := hrel d hd_norm
      simpa [d] using this
    refine ⟨τ, δ - ‖d‖, hτ, sub_pos.mpr hd_norm, htz_face, ?_⟩
    intro v hv
    have hdv : ‖d + v‖ < δ := by
      calc
        ‖d + v‖ ≤ ‖d‖ + ‖v‖ := norm_add_le d v
        _ < δ := by linarith
    have hmem := (hrel (d + v) hdv).1
    have heq : x_c + ((d + v : Perp n.1) : R3) = τ • z + (v : R3) := by
      change x_c + ((τ • z - x_c) + (v : R3)) = τ • z + (v : R3)
      abel
    rwa [heq] at hmem
  choose cone hcone_open hcone_ne hcone_prop using hcone_data
  have hdisj : Pairwise (fun n₁ n₂ : flatFaceNormals K => Disjoint (cone n₁) (cone n₂)) := by
    intro n₁ n₂ hne
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨τ₁, δ₁, hτ₁, hδ₁, hface₁, hball₁⟩ := hcone_prop n₁ z hz₁
    obtain ⟨τ₂, δ₂, hτ₂, _, hface₂, _⟩ := hcone_prop n₂ z hz₂
    have hn₁_ne : n₁.1.1 ≠ 0 := by
      intro h0eq
      have h1 : ‖n₁.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp n₁.1.2
      rw [h0eq, norm_zero] at h1; norm_num at h1
    have hn₂_ne : n₂.1.1 ≠ 0 := by
      intro h0eq
      have h1 : ‖n₂.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp n₂.1.2
      rw [h0eq, norm_zero] at h1; norm_num at h1
    have hfr₁ : τ₁ • z ∈ frontier K := exposedFace_subset_frontier hK.1 hn₁_ne hface₁
    have hfr₂ : τ₂ • z ∈ frontier K := exposedFace_subset_frontier hK.1 hn₂_ne hface₂
    have hτ_eq : τ₁ = τ₂ := by
      by_contra hτne
      rcases lt_or_gt_of_ne hτne with hlt | hgt
      · have hcomb : τ₁ • z = (1 - (1 - τ₁ / τ₂)) • (τ₂ • z) + (1 - τ₁ / τ₂) • (0 : R3) := by
          simp only [sub_sub_cancel, smul_zero, add_zero, smul_smul, div_mul_cancel₀ _ hτ₂.ne']
        have hint : τ₁ • z ∈ interior K := by
          rw [hcomb]
          exact convex_interior_segment_mem hK.2.1 h0 hface₂.1
            (sub_pos.mpr ((div_lt_one hτ₂).mpr hlt))
            (by linarith [div_pos hτ₁ hτ₂])
        exact hfr₁.2 hint
      · have hcomb : τ₂ • z = (1 - (1 - τ₂ / τ₁)) • (τ₁ • z) + (1 - τ₂ / τ₁) • (0 : R3) := by
          simp only [sub_sub_cancel, smul_zero, add_zero, smul_smul, div_mul_cancel₀ _ hτ₁.ne']
        have hint : τ₂ • z ∈ interior K := by
          rw [hcomb]
          exact convex_interior_segment_mem hK.2.1 h0 hface₁.1
            (sub_pos.mpr ((div_lt_one hτ₁).mpr hgt))
            (by linarith [div_pos hτ₂ hτ₁])
        exact hfr₂.2 hint
    let xstar : R3 := τ₁ • z
    have hx₂ : xstar ∈ exposedFace K n₂.1.1 := by simpa [xstar, hτ_eq] using hface₂
    have horth : ∀ v : Perp n₁.1.1, inner ℝ n₂.1.1 (v : R3) = 0 := by
      intro v
      by_cases hv0 : v = 0
      · subst hv0; simp
      · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        let t : ℝ := δ₁ / (2 * ‖v‖)
        have ht : 0 < t := div_pos hδ₁ (by positivity)
        have htv_norm : ‖t • v‖ < δ₁ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
          dsimp only [t]
          have : ‖v‖ ≠ 0 := hnv.ne'
          field_simp
          linarith
        have hp_mem : xstar + (t • v : Perp n₁.1.1) ∈ K := hball₁ (t • v) htv_norm
        have hm_mem : xstar + (-(t • v) : Perp n₁.1.1) ∈ K :=
          hball₁ (-(t • v)) (by simpa using htv_norm)
        have hp_le := inner_le_supportFn hK.1 n₂.1.1 hp_mem
        have hm_le := inner_le_supportFn hK.1 n₂.1.1 hm_mem
        simp only [Submodule.coe_smul_of_tower, Submodule.coe_neg, inner_add_right,
          inner_neg_right, real_inner_smul_right, hx₂.2] at hp_le hm_le
        have hmul0 : t * inner ℝ n₂.1.1 (v : R3) = 0 := by linarith
        exact (mul_eq_zero.mp hmul0).resolve_left ht.ne'
    have hn₁_norm : ‖n₁.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp n₁.1.2
    have hn₂_norm : ‖n₂.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp n₂.1.2
    let u : R3 := n₂.1.1 - (inner ℝ n₁.1.1 n₂.1.1) • n₁.1.1
    have hu_perp : u ∈ Perp n₁.1.1 := by
      intro a ha
      rw [Submodule.mem_span_singleton] at ha
      rcases ha with ⟨c, rfl⟩
      simp only [u, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hn₁_norm]
      ring
    have hu0 := horth ⟨u, hu_perp⟩
    simp only [u, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hn₂_norm, real_inner_comm n₁.1.1 n₂.1.1] at hu0
    have hsq : inner ℝ n₁.1.1 n₂.1.1 = 1 ∨ inner ℝ n₁.1.1 n₂.1.1 = -1 := by
      have : (inner ℝ n₁.1.1 n₂.1.1 - 1) * (inner ℝ n₁.1.1 n₂.1.1 + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h1 | h2
      · left; linarith
      · right; linarith
    rcases hsq with hpos1 | hneg1
    · have hnorm_sub : ‖n₁.1.1 - n₂.1.1‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
          real_inner_comm n₁.1.1 n₂.1.1, hn₁_norm, hn₂_norm, hpos1]
        norm_num
      have heq : n₁.1.1 = n₂.1.1 := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sub))
      exact hne (Subtype.ext (Subtype.ext heq))
    · have hnorm_add : ‖n₁.1.1 + n₂.1.1‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
          real_inner_comm n₁.1.1 n₂.1.1, hn₁_norm, hn₂_norm, hneg1]
        norm_num
      have hneg_eq : n₁.1.1 = -n₂.1.1 :=
        eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_add))
      have hβ₁ : 0 < supportFn K n₁.1.1 := supportFn_pos_of_zero_mem_interior hK.1 h0 hn₁_ne
      have hβ₂ : 0 < supportFn K n₂.1.1 := supportFn_pos_of_zero_mem_interior hK.1 h0 hn₂_ne
      have h1 : -supportFn K n₂.1.1 = supportFn K n₁.1.1 := by
        rw [← hface₁.2, hneg_eq, inner_neg_left, hx₂.2]
      linarith
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense R3
  have hpick : ∀ n : flatFaceNormals K, ∃ d ∈ D, d ∈ cone n := fun n => by
    rcases hD_dense.inter_open_nonempty (cone n) (hcone_open n) (hcone_ne n) with ⟨d, hdC, hdD⟩
    exact ⟨d, hdD, hdC⟩
  choose f hfD hfC using hpick
  have hf_inj : Function.Injective f := by
    intro n₁ n₂ heq
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne) (hfC n₁) (heq ▸ hfC n₂)
  have : Countable D := hD_count.to_subtype
  have : Countable (flatFaceNormals K) :=
    Function.Injective.countable (f := fun n => (⟨f n, hfD n⟩ : D))
      (fun n₁ n₂ h => hf_inj (congrArg Subtype.val h))
  exact Set.to_countable (flatFaceNormals K)

/-- Lemma 4.3, part 2 (parameterized by great-circle measure zero):
    `E_flat` is measurable and has `σSphere`-measure `0`. -/
theorem flat_faces_countable_measure_zero_of_gc
    (hgc : ∀ n : R3, n ≠ 0 → σSphere {u : S2 | inner ℝ n u.1 = 0} = 0)
    {K : Set R3} (hK : IsConvexBody K) (h0 : (0 : R3) ∈ interior K) :
    MeasurableSet (flatFaceGreatCircles K) ∧ σSphere (flatFaceGreatCircles K) = 0 := by
  have hcount := flatFaceNormals_countable hK h0
  constructor
  · refine MeasurableSet.biUnion hcount (fun n _ => ?_)
    exact (isClosed_eq (continuous_const.inner continuous_subtype_val) continuous_const).measurableSet
  · refine (measure_biUnion_null_iff hcount).mpr (fun n _ => ?_)
    have hn_ne : n.1 ≠ 0 := by
      intro h0eq
      have h1 : ‖n.1‖ = 1 := mem_sphere_zero_iff_norm.mp n.2
      rw [h0eq, norm_zero] at h1
      norm_num at h1
    exact hgc n.1 hn_ne

end Lemma43

end
end Hadwiger3D
