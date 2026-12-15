import Solution.SegmentFree.MeasureZero

open Set Metric Topology MeasureTheory
open scoped ENNReal

namespace Hadwiger3D.SegmentFreeAux

noncomputable section

/-- 2-dimensional Euclidean space `ℝ²`. -/
abbrev R2 := EuclideanSpace ℝ (Fin 2)

/-- Embed `x' ∈ ℝ²` at height `z` into `ℝ³`. -/
def embed3 (z : ℝ) (x : R2) : R3 :=
  WithLp.toLp 2 ![x 0, x 1, z]

/-- Project `x ∈ ℝ³` onto its first two coordinates in `ℝ²`. -/
def proj2 (x : R3) : R2 :=
  WithLp.toLp 2 ![x 0, x 1]

/-- 90-degree rotation of `e ∈ ℝ²`. -/
def rot90 (e : R2) : R2 :=
  WithLp.toLp 2 ![-(e 1), e 0]

@[simp] lemma embed3_zero (z : ℝ) (x : R2) : embed3 z x 0 = x 0 := rfl
@[simp] lemma embed3_one (z : ℝ) (x : R2) : embed3 z x 1 = x 1 := rfl
@[simp] lemma embed3_two (z : ℝ) (x : R2) : embed3 z x 2 = z := rfl

@[simp] lemma proj2_zero (x : R3) : proj2 x 0 = x 0 := rfl
@[simp] lemma proj2_one (x : R3) : proj2 x 1 = x 1 := rfl

@[simp] lemma rot90_zero (e : R2) : rot90 e 0 = -(e 1) := rfl
@[simp] lemma rot90_one (e : R2) : rot90 e 1 = e 0 := rfl

lemma embed3_proj2 (x : R3) : embed3 (x 2) (proj2 x) = x := by
  ext i
  fin_cases i <;> rfl

lemma proj2_embed3 (z : ℝ) (x : R2) : proj2 (embed3 z x) = x := by
  ext i
  fin_cases i <;> rfl

lemma embed3_add (z₁ z₂ : ℝ) (x₁ x₂ : R2) :
    embed3 (z₁ + z₂) (x₁ + x₂) = embed3 z₁ x₁ + embed3 z₂ x₂ := by
  ext i
  fin_cases i <;> simp [embed3]

lemma embed3_sub (z₁ z₂ : ℝ) (x₁ x₂ : R2) :
    embed3 (z₁ - z₂) (x₁ - x₂) = embed3 z₁ x₁ - embed3 z₂ x₂ := by
  ext i
  fin_cases i <;> simp [embed3]

lemma embed3_smul (a z : ℝ) (x : R2) :
    embed3 (a * z) (a • x) = a • embed3 z x := by
  ext i
  fin_cases i <;> simp [embed3]

lemma embed3_affine_comb (q : ℝ) {a b : ℝ} (hab : a + b = 1) (x₁ x₂ : R2) :
    embed3 q (a • x₁ + b • x₂) = a • embed3 q x₁ + b • embed3 q x₂ := by
  have hq : a * q + b * q = q := by
    calc
      a * q + b * q = (a + b) * q := by ring
      _ = q := by rw [hab, one_mul]
  rw [← embed3_smul, ← embed3_smul, ← embed3_add, hq]

lemma continuous_embed3 (z : ℝ) : Continuous (embed3 z) := by
  have h1 : Continuous (fun x : R2 => (![x 0, x 1, z] : Fin 3 → ℝ)) := by
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · exact (EuclideanSpace.proj (0 : Fin 2)).continuous
    · exact (EuclideanSpace.proj (1 : Fin 2)).continuous
    · exact continuous_const
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp h1

lemma norm_sq_R2 (x : R2) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

lemma norm_sq_R3 (x : R3) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs, add_assoc]

lemma inner_R2 (x y : R2) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

lemma norm_rot90 (e : R2) : ‖rot90 e‖ = ‖e‖ := by
  have hsq : ‖rot90 e‖ ^ 2 = ‖e‖ ^ 2 := by
    rw [norm_sq_R2, norm_sq_R2]
    simp
    ring
  nlinarith [norm_nonneg (rot90 e), norm_nonneg e]

lemma inner_rot90 (e : R2) : inner ℝ e (rot90 e) = 0 := by
  rw [inner_R2]
  simp
  ring

lemma decomp_R2 {e : R2} (he : ‖e‖ = 1) (x : R2) :
    x = (inner ℝ x (rot90 e)) • rot90 e + (inner ℝ x e) • e := by
  have hesq : (e 0) ^ 2 + (e 1) ^ 2 = 1 := by
    have := norm_sq_R2 e
    rw [he] at this
    linarith
  ext i
  fin_cases i
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rot90_zero, inner_R2, rot90_one]
    calc
      x 0 = x 0 * ((e 0) ^ 2 + (e 1) ^ 2) := by rw [hesq, mul_one]
      _ = (x 0 * -(e 1) + x 1 * e 0) * -(e 1) + (x 0 * e 0 + x 1 * e 1) * e 0 := by ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rot90_zero, inner_R2, rot90_one]
    calc
      x 1 = x 1 * ((e 0) ^ 2 + (e 1) ^ 2) := by rw [hesq, mul_one]
      _ = (x 0 * -(e 1) + x 1 * e 0) * e 0 + (x 0 * e 0 + x 1 * e 1) * e 1 := by ring

lemma norm_sq_decomp_R2 {e : R2} (he : ‖e‖ = 1) (x : R2) :
    ‖x‖ ^ 2 = (inner ℝ x (rot90 e)) ^ 2 + (inner ℝ x e) ^ 2 := by
  have hesq : (e 0) ^ 2 + (e 1) ^ 2 = 1 := by
    have := norm_sq_R2 e
    rw [he] at this
    linarith
  rw [norm_sq_R2, inner_R2, inner_R2]
  simp
  nlinarith

lemma norm_embed3_one_ge_one (v : R2) : 1 ≤ ‖embed3 1 v‖ := by
  have hsq : 1 ≤ ‖embed3 1 v‖ ^ 2 := by
    rw [norm_sq_R3]
    simp
    positivity
  nlinarith [norm_nonneg (embed3 1 v)]

/-- Normalization map `Φ(v) = (v, 1) / ‖(v, 1)‖ : ℝ² → S²`. -/
def slopeMap (v : R2) : S2 :=
  ⟨‖embed3 1 v‖⁻¹ • embed3 1 v, mem_sphere_zero_iff_norm.mpr (by
    have hpos : 0 < ‖embed3 1 v‖ := lt_of_lt_of_le zero_lt_one (norm_embed3_one_ge_one v)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne'])⟩

/-- `Φ : ℝ² → S²` is 1-Lipschitz. -/
lemma slopeMap_lipschitz (v₁ v₂ : R2) :
    dist (slopeMap v₁).1 (slopeMap v₂).1 ≤ dist v₁ v₂ := by
  let z₁ : R3 := embed3 1 v₁
  let z₂ : R3 := embed3 1 v₂
  have hz₁ : 1 ≤ ‖z₁‖ := norm_embed3_one_ge_one v₁
  have hz₂ : 1 ≤ ‖z₂‖ := norm_embed3_one_ge_one v₂
  have hz₁_pos : 0 < ‖z₁‖ := by linarith
  have hz₂_pos : 0 < ‖z₂‖ := by linarith
  have hdiff_sq : ‖z₁ - z₂‖ ^ 2 = ‖v₁ - v₂‖ ^ 2 := by
    rw [norm_sq_R3, norm_sq_R2]
    simp [z₁, z₂]
  have h1 : ‖z₁ - z₂‖ ^ 2 = ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 - 2 * inner ℝ z₁ z₂ := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm z₁ z₂]
    ring
  have h2 : ‖(slopeMap v₁).1 - (slopeMap v₂).1‖ ^ 2 =
      2 - 2 * (‖z₁‖⁻¹ * ‖z₂‖⁻¹ * inner ℝ z₁ z₂) := by
    have hn₁ : ‖(slopeMap v₁).1‖ = 1 := mem_sphere_zero_iff_norm.mp (slopeMap v₁).2
    have hn₂ : ‖(slopeMap v₂).1‖ = 1 := mem_sphere_zero_iff_norm.mp (slopeMap v₂).2
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm (slopeMap v₁).1 (slopeMap v₂).1, hn₁, hn₂]
    have hinner : inner ℝ (slopeMap v₁).1 (slopeMap v₂).1 = ‖z₁‖⁻¹ * ‖z₂‖⁻¹ * inner ℝ z₁ z₂ := by
      simp only [slopeMap, z₁, z₂, real_inner_smul_left, real_inner_smul_right]
      ring
    rw [hinner]
    ring
  have hprod : ‖z₁‖ * ‖z₂‖ * ‖(slopeMap v₁).1 - (slopeMap v₂).1‖ ^ 2 =
      ‖v₁ - v₂‖ ^ 2 - (‖z₁‖ - ‖z₂‖) ^ 2 := by
    rw [h2, ← hdiff_sq, h1]
    have hne1 : ‖z₁‖ ≠ 0 := hz₁_pos.ne'
    have hne2 : ‖z₂‖ ≠ 0 := hz₂_pos.ne'
    field_simp
    ring
  have hsq_le : ‖(slopeMap v₁).1 - (slopeMap v₂).1‖ ^ 2 ≤ ‖v₁ - v₂‖ ^ 2 := by
    have hge1 : 1 ≤ ‖z₁‖ * ‖z₂‖ := by nlinarith
    have hnn : 0 ≤ ‖(slopeMap v₁).1 - (slopeMap v₂).1‖ ^ 2 := sq_nonneg _
    have hsq0 : 0 ≤ (‖z₁‖ - ‖z₂‖) ^ 2 := sq_nonneg _
    nlinarith
  rw [dist_eq_norm, dist_eq_norm]
  nlinarith [norm_nonneg ((slopeMap v₁).1 - (slopeMap v₂).1), norm_nonneg (v₁ - v₂)]

/-- Predicate that no two linearly independent symmetric directions exist inside `K` at `c`. -/
def NoTwoIndepSymmDirs (K : Set R3) (c : R3) : Prop :=
  ∀ w₁ w₂ : R3, LinearIndependent ℝ ![w₁, w₂] →
    c + w₁ ∈ K → c - w₁ ∈ K → c + w₂ ∈ K → c - w₂ ∈ K → False

/-- Set of sphere directions arising from boundary points at height `q` with symmetric slope
    step `1 / (m + 1)` and `NoTwoIndepSymmDirs`. -/
def sliceDirSet (K : Set R3) (m : ℕ) (q : ℝ) : Set S2 :=
  {u : S2 | ∃ c' : R2, ∃ v : R2,
    embed3 q c' ∈ frontier K ∧
    NoTwoIndepSymmDirs K (embed3 q c') ∧
    embed3 q c' + (1 / ((m : ℝ) + 1)) • embed3 1 v ∈ K ∧
    embed3 q c' - (1 / ((m : ℝ) + 1)) • embed3 1 v ∈ K ∧
    (u = slopeMap v ∨ u.1 = -(slopeMap v).1)}

/-- Two distinct vectors `(v₁, 1)` and `(v₂, 1)` scaled by `a ≠ 0` are linearly independent. -/
lemma linIndep_embed3_one {a : ℝ} (ha : a ≠ 0) {v₁ v₂ : R2} (hne : v₁ ≠ v₂) :
    LinearIndependent ℝ ![a • embed3 1 v₁, a • embed3 1 v₂] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_two] at hg
  have h2 : g 0 * a + g 1 * a = 0 := by
    have := congrArg (fun x : R3 => x 2) hg
    simpa [embed3] using this
  have hsum : g 0 + g 1 = 0 := by
    have : (g 0 + g 1) * a = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right ha
  have h0 : g 0 * (a * (v₁ 0 - v₂ 0)) = 0 := by
    have := congrArg (fun x : R3 => x 0) hg
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, embed3_zero, PiLp.zero_apply] at this
    have hg1 : g 1 = -g 0 := by linarith
    rw [hg1] at this
    linarith
  have h1 : g 0 * (a * (v₁ 1 - v₂ 1)) = 0 := by
    have := congrArg (fun x : R3 => x 1) hg
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, embed3_one, PiLp.zero_apply] at this
    have hg1 : g 1 = -g 0 := by linarith
    rw [hg1] at this
    linarith
  have hg0 : g 0 = 0 := by
    by_contra hg0ne
    have hv0 : v₁ 0 = v₂ 0 := by
      have := (mul_eq_zero.mp h0).resolve_left hg0ne
      have := (mul_eq_zero.mp this).resolve_left ha
      linarith
    have hv1 : v₁ 1 = v₂ 1 := by
      have := (mul_eq_zero.mp h1).resolve_left hg0ne
      have := (mul_eq_zero.mp this).resolve_left ha
      linarith
    exact hne (by ext i; fin_cases i <;> assumption)
  intro i
  fin_cases i
  · exact hg0
  · change g 1 = 0; linarith

/-- A nonzero horizontal vector `(d, 0)` and a sloped vector `a • (v, 1)` (`a ≠ 0`) are linearly independent. -/
lemma linIndep_horiz_sloped {d : R2} (hd : d ≠ 0) {a : ℝ} (ha : a ≠ 0) (v : R2) :
    LinearIndependent ℝ ![embed3 0 d, a • embed3 1 v] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_two] at hg
  have h2 : g 1 * a = 0 := by
    have := congrArg (fun x : R3 => x 2) hg
    simpa [embed3] using this
  have hg1 : g 1 = 0 := (mul_eq_zero.mp h2).resolve_right ha
  have hg0 : g 0 = 0 := by
    by_contra hg0ne
    have h0 : g 0 * d 0 = 0 := by
      have := congrArg (fun x : R3 => x 0) hg
      simpa [hg1, embed3] using this
    have h1 : g 0 * d 1 = 0 := by
      have := congrArg (fun x : R3 => x 1) hg
      simpa [hg1, embed3] using this
    exact hd (by
      ext i
      fin_cases i
      · exact (mul_eq_zero.mp h0).resolve_left hg0ne
      · exact (mul_eq_zero.mp h1).resolve_left hg0ne)
  intro i
  fin_cases i
  · exact hg0
  · exact hg1

section Profile2D

/-- Boundary profile function `ψ_e(t)` of a 2D convex body `Q` around `oq` in direction `e`. -/
def sliceProfile (Q : Set R2) (oq e : R2) (t : ℝ) : ℝ :=
  sSup {y : ℝ | oq + t • rot90 e + y • e ∈ Q}

/-- Open half-strip `W_e` of half-width `r₀ / 2` in direction `e`. -/
def sliceStrip (oq : R2) (r₀ : ℝ) (e : R2) : Set R2 :=
  {x : R2 | |inner ℝ (x - oq) (rot90 e)| < r₀ / 2} ∩ {x : R2 | 0 < inner ℝ (x - oq) e}

lemma isOpen_sliceStrip (oq : R2) (r₀ : ℝ) (e : R2) : IsOpen (sliceStrip oq r₀ e) := by
  refine IsOpen.inter ?_ ?_
  · exact isOpen_lt
      (Continuous.abs (Continuous.inner (continuous_id.sub continuous_const) continuous_const))
      continuous_const
  · exact isOpen_lt continuous_const
      (Continuous.inner (continuous_id.sub continuous_const) continuous_const)

lemma sliceProfile_strip_int {Q : Set R2} {oq e : R2} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hball : Metric.ball oq (2 * r₀) ⊆ interior Q) (he : ‖e‖ = 1)
    {t y : ℝ} (ht : |t| ≤ 3 / 2 * r₀) (hy0 : 0 ≤ y) (hy1 : y ≤ r₀) :
    oq + t • rot90 e + y • e ∈ interior Q := by
  apply hball
  rw [Metric.mem_ball, dist_eq_norm]
  have hsub : oq + t • rot90 e + y • e - oq = t • rot90 e + y • e := by abel
  rw [hsub]
  have hsq : ‖t • rot90 e + y • e‖ ^ 2 = t ^ 2 + y ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm e (rot90 e), inner_rot90 e, norm_rot90 e, he]
    ring
  have ht2 : t ^ 2 ≤ (3 / 2 * r₀) ^ 2 := by
    rw [← sq_abs t]
    exact pow_le_pow_left₀ (abs_nonneg t) ht 2
  have hy2 : y ^ 2 ≤ r₀ ^ 2 := pow_le_pow_left₀ hy0 hy1 2
  have hlt : ‖t • rot90 e + y • e‖ ^ 2 < (2 * r₀) ^ 2 := by nlinarith
  nlinarith [norm_nonneg (t • rot90 e + y • e)]

lemma sliceProfile_bdd_nonempty {Q : Set R2} {oq e : R2} {r₀ R₀ : ℝ}
    (hr₀ : 0 < r₀) (hball : Metric.ball oq (2 * r₀) ⊆ interior Q)
    (hQ_sub : Q ⊆ Metric.closedBall oq R₀) (he : ‖e‖ = 1)
    {t : ℝ} (ht : |t| ≤ 3 / 2 * r₀) :
    BddAbove {y : ℝ | oq + t • rot90 e + y • e ∈ Q} ∧
    {y : ℝ | oq + t • rot90 e + y • e ∈ Q}.Nonempty := by
  constructor
  · refine ⟨R₀, fun y hy => ?_⟩
    have hnorm : ‖oq + t • rot90 e + y • e - oq‖ ≤ R₀ := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hQ_sub hy
    have hsub : oq + t • rot90 e + y • e - oq = t • rot90 e + y • e := by abel
    rw [hsub] at hnorm
    have hinner : inner ℝ (t • rot90 e + y • e) e = y := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_comm e (rot90 e), inner_rot90 e, real_inner_self_eq_norm_sq, he]
      ring
    have hcs := abs_real_inner_le_norm (t • rot90 e + y • e) e
    rw [hinner, he, mul_one] at hcs
    linarith [(abs_le.mp hcs).2]
  · exact ⟨r₀, interior_subset (s := Q) (sliceProfile_strip_int hr₀ hball he ht hr₀.le le_rfl)⟩

lemma sliceProfile_mem {Q : Set R2} {oq e : R2} {r₀ R₀ : ℝ}
    (hQ_closed : IsClosed Q) (hr₀ : 0 < r₀) (hball : Metric.ball oq (2 * r₀) ⊆ interior Q)
    (hQ_sub : Q ⊆ Metric.closedBall oq R₀) (he : ‖e‖ = 1)
    {t : ℝ} (ht : |t| ≤ 3 / 2 * r₀) :
    oq + t • rot90 e + sliceProfile Q oq e t • e ∈ Q := by
  obtain ⟨hbdd, hne⟩ := sliceProfile_bdd_nonempty hr₀ hball hQ_sub he ht
  have hcl_set : IsClosed {y : ℝ | oq + t • rot90 e + y • e ∈ Q} := by
    have hcont : Continuous (fun y : ℝ => oq + t • rot90 e + y • e) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact hQ_closed.preimage hcont
  exact hcl_set.csSup_mem hne hbdd

lemma sliceProfile_bounds {Q : Set R2} {oq e : R2} {r₀ R₀ : ℝ}
    (hr₀ : 0 < r₀) (hball : Metric.ball oq (2 * r₀) ⊆ interior Q)
    (hQ_sub : Q ⊆ Metric.closedBall oq R₀) (he : ‖e‖ = 1)
    {t : ℝ} (ht : |t| ≤ 3 / 2 * r₀) :
    r₀ ≤ sliceProfile Q oq e t ∧ sliceProfile Q oq e t ≤ R₀ := by
  obtain ⟨hbdd, hne⟩ := sliceProfile_bdd_nonempty hr₀ hball hQ_sub he ht
  constructor
  · exact le_csSup hbdd (interior_subset (s := Q) (sliceProfile_strip_int hr₀ hball he ht hr₀.le le_rfl))
  · refine csSup_le hne (fun y hy => ?_)
    have hnorm : ‖oq + t • rot90 e + y • e - oq‖ ≤ R₀ := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hQ_sub hy
    have hsub : oq + t • rot90 e + y • e - oq = t • rot90 e + y • e := by abel
    rw [hsub] at hnorm
    have hinner : inner ℝ (t • rot90 e + y • e) e = y := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_comm e (rot90 e), inner_rot90 e, real_inner_self_eq_norm_sq, he]
      ring
    have hcs := abs_real_inner_le_norm (t • rot90 e + y • e) e
    rw [hinner, he, mul_one] at hcs
    linarith [(abs_le.mp hcs).2]

lemma sliceProfile_concave {Q : Set R2} {oq e : R2} {r₀ R₀ : ℝ}
    (hQ_closed : IsClosed Q) (hQ_conv : Convex ℝ Q)
    (hr₀ : 0 < r₀) (hball : Metric.ball oq (2 * r₀) ⊆ interior Q)
    (hQ_sub : Q ⊆ Metric.closedBall oq R₀) (he : ‖e‖ = 1)
    {t₁ t₂ α β : ℝ} (ht₁ : |t₁| ≤ 3 / 2 * r₀) (ht₂ : |t₂| ≤ 3 / 2 * r₀)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) :
    α * sliceProfile Q oq e t₁ + β * sliceProfile Q oq e t₂ ≤
      sliceProfile Q oq e (α * t₁ + β * t₂) := by
  have ht_mid : |α * t₁ + β * t₂| ≤ 3 / 2 * r₀ := by
    calc
      |α * t₁ + β * t₂| ≤ |α * t₁| + |β * t₂| := abs_add_le _ _
      _ = α * |t₁| + β * |t₂| := by rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ]
      _ ≤ α * (3 / 2 * r₀) + β * (3 / 2 * r₀) := by nlinarith
      _ = 3 / 2 * r₀ := by nlinarith
  obtain ⟨hbdd, _⟩ := sliceProfile_bdd_nonempty hr₀ hball hQ_sub he ht_mid
  apply le_csSup hbdd
  have hpt1 := sliceProfile_mem hQ_closed hr₀ hball hQ_sub he ht₁
  have hpt2 := sliceProfile_mem hQ_closed hr₀ hball hQ_sub he ht₂
  have hcomb : oq + (α * t₁ + β * t₂) • rot90 e +
      (α * sliceProfile Q oq e t₁ + β * sliceProfile Q oq e t₂) • e =
      α • (oq + t₁ • rot90 e + sliceProfile Q oq e t₁ • e) +
      β • (oq + t₂ • rot90 e + sliceProfile Q oq e t₂ • e) := by
    have h1 : α • oq + β • oq = oq := by rw [← add_smul, hαβ, one_smul]
    calc
      oq + (α * t₁ + β * t₂) • rot90 e +
          (α * sliceProfile Q oq e t₁ + β * sliceProfile Q oq e t₂) • e
          = (α • oq + β • oq) + (α * t₁ + β * t₂) • rot90 e +
            (α * sliceProfile Q oq e t₁ + β * sliceProfile Q oq e t₂) • e := by rw [h1]
      _ = α • (oq + t₁ • rot90 e + sliceProfile Q oq e t₁ • e) +
          β • (oq + t₂ • rot90 e + sliceProfile Q oq e t₂ • e) := by module
  show oq + (α * t₁ + β * t₂) • rot90 e +
    (α * sliceProfile Q oq e t₁ + β * sliceProfile Q oq e t₂) • e ∈ Q
  rw [hcomb]
  exact hQ_conv hpt1 hpt2 hα hβ hαβ

lemma sliceProfile_lip {Q : Set R2} {oq e : R2} {r₀ R₀ : ℝ}
    (hQ_closed : IsClosed Q) (hQ_conv : Convex ℝ Q)
    (hr₀ : 0 < r₀) (hball : Metric.ball oq (2 * r₀) ⊆ interior Q)
    (hQ_sub : Q ⊆ Metric.closedBall oq R₀) (he : ‖e‖ = 1)
    {t₁ t₂ : ℝ} (ht₁ : |t₁| ≤ r₀) (ht₂ : |t₂| ≤ r₀) :
    |sliceProfile Q oq e t₂ - sliceProfile Q oq e t₁| ≤ (2 * R₀ / r₀) * |t₂ - t₁| := by
  have h_one_side : ∀ {s₁ s₂ : ℝ}, |s₁| ≤ r₀ → |s₂| ≤ r₀ → s₁ ≠ s₂ →
      sliceProfile Q oq e s₂ - sliceProfile Q oq e s₁ ≤ (2 * R₀ / r₀) * |s₂ - s₁| := by
    intro s₁ s₂ hs₁ hs₂ hne
    let δ : ℝ := |s₂ - s₁|
    have hδ : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
    let sgn : ℝ := if s₁ < s₂ then 1 else -1
    let s₀ : ℝ := s₁ - (r₀ / 2) * sgn
    have hs₀_abs : |s₀| ≤ 3 / 2 * r₀ := by
      have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
      calc
        |s₀| ≤ |s₁| + |(r₀ / 2) * sgn| := abs_sub s₁ ((r₀ / 2) * sgn)
        _ = |s₁| + r₀ / 2 := by rw [abs_mul, hsgn_abs, mul_one, abs_of_pos (half_pos hr₀)]
        _ ≤ 3 / 2 * r₀ := by linarith
    have hs₁_eq : s₁ = (δ / (δ + r₀ / 2)) * s₀ + ((r₀ / 2) / (δ + r₀ / 2)) * s₂ := by
      have hden_pos : 0 < δ + r₀ / 2 := by positivity
      have hsgn_diff : s₂ - s₁ = sgn * δ := by
        dsimp only [sgn, δ]
        split_ifs with hlt
        · rw [one_mul, abs_of_pos (sub_pos.mpr hlt)]
        · push Not at hlt
          have hlt' : s₂ < s₁ := lt_of_le_of_ne hlt hne.symm
          rw [abs_of_neg (sub_neg.mpr hlt')]; ring
      dsimp only [s₀]
      field_simp
      nlinarith [hsgn_diff]
    have hden_pos : 0 < δ + r₀ / 2 := by positivity
    have hconc := sliceProfile_concave hQ_closed hQ_conv hr₀ hball hQ_sub he (t₁ := s₀) (t₂ := s₂)
      hs₀_abs (by linarith) (div_nonneg hδ.le hden_pos.le) (div_nonneg (half_pos hr₀).le hden_pos.le)
      (by field_simp)
    rw [← hs₁_eq] at hconc
    have hb0 := sliceProfile_bounds hr₀ hball hQ_sub he hs₀_abs
    have hb1 := sliceProfile_bounds hr₀ hball hQ_sub he (by linarith : |s₁| ≤ 3 / 2 * r₀)
    have hmul := mul_le_mul_of_nonneg_right hconc hden_pos.le
    have hsimp : ((δ / (δ + r₀ / 2)) * sliceProfile Q oq e s₀ +
        (r₀ / 2) / (δ + r₀ / 2) * sliceProfile Q oq e s₂) * (δ + r₀ / 2) =
        δ * sliceProfile Q oq e s₀ + (r₀ / 2) * sliceProfile Q oq e s₂ := by
      field_simp
    rw [hsimp] at hmul
    have hstep1 : (r₀ / 2) * (sliceProfile Q oq e s₂ - sliceProfile Q oq e s₁) ≤
        δ * (sliceProfile Q oq e s₁ - sliceProfile Q oq e s₀) := by linarith
    have hstep2 : δ * (sliceProfile Q oq e s₁ - sliceProfile Q oq e s₀) ≤ δ * R₀ := by nlinarith
    have hstep3 : (r₀ / 2) * (sliceProfile Q oq e s₂ - sliceProfile Q oq e s₁) ≤ δ * R₀ :=
      le_trans hstep1 hstep2
    have hr2 : 0 < r₀ / 2 := half_pos hr₀
    have hdiv : sliceProfile Q oq e s₂ - sliceProfile Q oq e s₁ ≤ (δ * R₀) / (r₀ / 2) :=
      (le_div_iff₀ hr2).mpr (by linarith)
    have heq : (δ * R₀) / (r₀ / 2) = (2 * R₀ / r₀) * δ := by field_simp
    linarith
  by_cases heq : t₁ = t₂
  · subst heq; simp
  · rw [abs_le]
    constructor
    · have h1 := h_one_side ht₂ ht₁ (Ne.symm heq)
      rw [abs_sub_comm] at h1
      linarith
    · exact h_one_side ht₁ ht₂ heq

lemma sliceProfile_graph {Q : Set R2} {oq e : R2} {r₀ R₀ : ℝ}
    (hQ_closed : IsClosed Q) (hQ_conv : Convex ℝ Q)
    (hr₀ : 0 < r₀) (hball : Metric.ball oq (2 * r₀) ⊆ interior Q)
    (hQ_sub : Q ⊆ Metric.closedBall oq R₀) (he : ‖e‖ = 1)
    {p : R2} (hp_fr : p ∈ frontier Q) (hpW : p ∈ sliceStrip oq r₀ e) :
    let t := inner ℝ (p - oq) (rot90 e)
    |t| < r₀ / 2 ∧ p = oq + t • rot90 e + sliceProfile Q oq e t • e := by
  dsimp only
  refine ⟨hpW.1, ?_⟩
  let t := inner ℝ (p - oq) (rot90 e)
  let y := inner ℝ (p - oq) e
  have hp_eq : p = oq + t • rot90 e + y • e := by
    have hdec := decomp_R2 he (p - oq)
    have : p = oq + (p - oq) := by abel
    rw [this, hdec, add_assoc]
  have ht_lt : |t| < r₀ / 2 := hpW.1
  have ht_bound : |t| ≤ 3 / 2 * r₀ := by linarith
  have hpQ : p ∈ Q := by
    rw [frontier_eq_diff_interior_of_isClosed hQ_closed] at hp_fr
    exact hp_fr.1
  obtain ⟨hbdd, _⟩ := sliceProfile_bdd_nonempty hr₀ hball hQ_sub he ht_bound
  have hy_le : y ≤ sliceProfile Q oq e t := le_csSup hbdd (by simpa [← hp_eq] using hpQ)
  have hy_pos : 0 < y := hpW.2
  have hy_eq : y = sliceProfile Q oq e t := by
    by_contra hne
    have hy_lt : y < sliceProfile Q oq e t := lt_of_le_of_ne hy_le hne
    have hψ_pos : 0 < sliceProfile Q oq e t := lt_trans hy_pos hy_lt
    have hbase_int : oq + t • rot90 e ∈ interior Q := by
      simpa using sliceProfile_strip_int hr₀ hball he ht_bound le_rfl hr₀.le
    have htop_Q : oq + t • rot90 e + sliceProfile Q oq e t • e ∈ Q :=
      sliceProfile_mem hQ_closed hr₀ hball hQ_sub he ht_bound
    let s : ℝ := 1 - y / sliceProfile Q oq e t
    have hs0 : 0 < s := sub_pos.mpr ((div_lt_one hψ_pos).mpr hy_lt)
    have hs1 : s ≤ 1 := by
      have : 0 ≤ y / sliceProfile Q oq e t := div_nonneg hy_pos.le hψ_pos.le
      linarith
    have hcomb : p = (1 - s) • (oq + t • rot90 e + sliceProfile Q oq e t • e) +
        s • (oq + t • rot90 e) := by
      have h1ms : 1 - s = y / sliceProfile Q oq e t := by ring
      rw [hp_eq, h1ms, smul_add, smul_smul, div_mul_cancel₀ _ hψ_pos.ne']
      have hadd : (y / sliceProfile Q oq e t) • (oq + t • rot90 e) + s • (oq + t • rot90 e) =
          oq + t • rot90 e := by
        rw [← add_smul]
        have : y / sliceProfile Q oq e t + s = 1 := by ring
        rw [this, one_smul]
      calc
        oq + t • rot90 e + y • e = (oq + t • rot90 e) + y • e := rfl
        _ = ((y / sliceProfile Q oq e t) • (oq + t • rot90 e) + s • (oq + t • rot90 e)) + y • e := by
          rw [hadd]
        _ = (y / sliceProfile Q oq e t) • (oq + t • rot90 e) + y • e + s • (oq + t • rot90 e) := by
          abel
    have hp_int : p ∈ interior Q := by
      rw [hcomb]
      exact convex_interior_segment_mem hQ_conv hbase_int htop_Q hs0 hs1
    exact hp_fr.2 hp_int
  rw [← hy_eq]
  exact hp_eq

lemma sliceStrip_finite_cover {Q : Set R2} {oq : R2} {r₀ : ℝ}
    (hQ_comp : IsCompact Q) (hoq_int : oq ∈ interior Q) (hr₀ : 0 < r₀) :
    ∃ E_fin : Set R2, E_fin.Finite ∧ (∀ e ∈ E_fin, ‖e‖ = 1) ∧
      frontier Q ⊆ ⋃ e ∈ E_fin, sliceStrip oq r₀ e := by
  have hfrQ_comp : IsCompact (frontier Q) :=
    hQ_comp.of_isClosed_subset isClosed_frontier (by
      rw [frontier_eq_diff_interior_of_isClosed hQ_comp.isClosed]; exact sdiff_subset)
  have hcover_all : frontier Q ⊆ ⋃ e ∈ {e : R2 | ‖e‖ = 1}, sliceStrip oq r₀ e := by
    intro p hp
    have hp_ne : p ≠ oq := fun h => hp.2 (h ▸ hoq_int)
    have hnorm_pos : 0 < ‖p - oq‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp_ne)
    let e : R2 := ‖p - oq‖⁻¹ • (p - oq)
    have he : ‖e‖ = 1 := by
      dsimp only [e]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
        inv_mul_cancel₀ hnorm_pos.ne']
    rw [mem_iUnion₂]
    refine ⟨e, he, ?_, ?_⟩
    · show |inner ℝ (p - oq) (rot90 e)| < r₀ / 2
      have horth : inner ℝ (p - oq) (rot90 e) = 0 := by
        have hpe : p - oq = ‖p - oq‖ • e := by
          dsimp only [e]
          rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
        rw [hpe, real_inner_smul_left, inner_rot90 e, mul_zero]
      rw [horth, abs_zero]
      exact half_pos hr₀
    · show 0 < inner ℝ (p - oq) e
      have hpe : p - oq = ‖p - oq‖ • e := by
        dsimp only [e]
        rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
      rw [hpe, real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
      exact hnorm_pos
  obtain ⟨E_fin, hE_sub, hE_fin, hE_cover⟩ :=
    hfrQ_comp.elim_finite_subcover_image (fun e _ => isOpen_sliceStrip oq r₀ e) hcover_all
  exact ⟨E_fin, hE_fin, fun e he => hE_sub he, hE_cover⟩

end Profile2D

end
end Hadwiger3D.SegmentFreeAux
