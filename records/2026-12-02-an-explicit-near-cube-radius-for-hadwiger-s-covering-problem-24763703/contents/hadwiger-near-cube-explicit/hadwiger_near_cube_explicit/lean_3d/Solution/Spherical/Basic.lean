import Solution.Interfaces

open Set Metric MeasureTheory
open scoped ENNReal Topology Pointwise

namespace Hadwiger3D

noncomputable section

/-- Standard basis vector `eᵢ` in `R3 = EuclideanSpace ℝ (Fin 3)`. -/
def stdBasisVec (i : Fin 3) : R3 :=
  EuclideanSpace.single i (1 : ℝ)

lemma norm_stdBasisVec (i : Fin 3) : ‖stdBasisVec i‖ = 1 := by
  simp [stdBasisVec]

lemma inner_stdBasisVec (i : Fin 3) (x : R3) : inner ℝ (stdBasisVec i) x = x i := by
  simp [stdBasisVec, EuclideanSpace.inner_single_left]

lemma inner_stdBasisVec_right (x : R3) (i : Fin 3) : inner ℝ x (stdBasisVec i) = x i := by
  simp [stdBasisVec, EuclideanSpace.inner_single_right]

lemma orthonormal_stdBasisVec : Orthonormal ℝ stdBasisVec := by
  rw [orthonormal_iff_ite]
  intro i j
  simp [stdBasisVec, EuclideanSpace.inner_single_left]

/-- Induced map on the unit sphere `S²` from an orthogonal transformation `Q : R3 ≃ₗᵢ[ℝ] R3`. -/
def sphereMap (Q : R3 ≃ₗᵢ[ℝ] R3) : S2 → S2 :=
  fun u => ⟨Q u.1, by simp [mem_sphere_zero_iff_norm.mp u.2]⟩

@[simp]
lemma sphereMap_coe (Q : R3 ≃ₗᵢ[ℝ] R3) (u : S2) : (sphereMap Q u : R3) = Q u.1 := rfl

lemma continuous_sphereMap (Q : R3 ≃ₗᵢ[ℝ] R3) : Continuous (sphereMap Q) :=
  Continuous.subtype_mk (Q.continuous.comp continuous_subtype_val) _

/-- `sphereMap Q` as a homeomorphism `S2 ≃ₜ S2`. -/
def sphereHomeomorph (Q : R3 ≃ₗᵢ[ℝ] R3) : S2 ≃ₜ S2 where
  toFun := sphereMap Q
  invFun := sphereMap Q.symm
  left_inv u := Subtype.ext (Q.symm_apply_apply u.1)
  right_inv u := Subtype.ext (Q.apply_symm_apply u.1)
  continuous_toFun := continuous_sphereMap Q
  continuous_invFun := continuous_sphereMap Q.symm

/-- `sphereMap Q` as a measurable equivalence `S2 ≃ᵐ S2`. -/
def sphereMeasurableEquiv (Q : R3 ≃ₗᵢ[ℝ] R3) : S2 ≃ᵐ S2 :=
  (sphereHomeomorph Q).toMeasurableEquiv

@[simp]
lemma coe_sphereMeasurableEquiv (Q : R3 ≃ₗᵢ[ℝ] R3) :
    ⇑(sphereMeasurableEquiv Q) = sphereMap Q := rfl

lemma toSphere_univ_R3 :
    (volume : Measure R3).toSphere Set.univ = ENNReal.ofReal (4 * Real.pi) := by
  rw [Measure.toSphere_apply_univ, finrank_euclideanSpace_fin, EuclideanSpace.volume_ball_fin_three]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  push_cast
  ring

lemma toSphere_preimage_sphereMap (Q : R3 ≃ₗᵢ[ℝ] R3) {s : Set S2} (hs : MeasurableSet s) :
    (volume : Measure R3).toSphere (sphereMap Q ⁻¹' s) = (volume : Measure R3).toSphere s := by
  have hs' : MeasurableSet (sphereMap Q ⁻¹' s) := (continuous_sphereMap Q).measurable hs
  rw [Measure.toSphere_apply' _ hs', Measure.toSphere_apply' _ hs]
  congr 1
  have hpre :
      Set.Ioo (0 : ℝ) 1 • ((Subtype.val : S2 → R3) '' (sphereMap Q ⁻¹' s)) =
        Q ⁻¹' (Set.Ioo (0 : ℝ) 1 • ((Subtype.val : S2 → R3) '' s)) := by
    ext x
    constructor
    · rintro ⟨r, hr, _, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨r, hr, (sphereMap Q u).1, ⟨sphereMap Q u, hu, rfl⟩, ?_⟩
      simp [sphereMap, map_smul]
    · rintro ⟨r, hr, _, ⟨v, hv, rfl⟩, hEq⟩
      refine ⟨r, hr, (sphereMap Q.symm v).1, ⟨sphereMap Q.symm v, ?_, rfl⟩, ?_⟩
      · simpa [sphereMap] using hv
      · apply Q.injective
        simpa [sphereMap, map_smul] using hEq
  rw [hpre]
  exact Q.measurePreserving.measure_preimage_emb Q.toMeasurableEquiv.measurableEmbedding _

/-- `O(3)`-invariance of `σSphere`: every linear isometry equivalence of `ℝ³` preserves `σSphere`. -/
theorem sphereMap_measurePreserving (Q : R3 ≃ₗᵢ[ℝ] R3) :
    MeasurePreserving (sphereMap Q) σSphere σSphere := by
  refine ⟨(continuous_sphereMap Q).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (continuous_sphereMap Q).measurable hs]
  simp only [σSphere, Measure.smul_apply, smul_eq_mul]
  rw [toSphere_preimage_sphereMap Q hs]

theorem σSphere_preimage_sphereMap (Q : R3 ≃ₗᵢ[ℝ] R3) (A : Set S2) :
    σSphere (sphereMap Q ⁻¹' A) = σSphere A :=
  (sphereMap_measurePreserving Q).measure_preimage_emb
    (sphereMeasurableEquiv Q).measurableEmbedding A

theorem integral_comp_sphereMap (Q : R3 ≃ₗᵢ[ℝ] R3) (g : S2 → ℝ) :
    ∫ u : S2, g (sphereMap Q u) ∂σSphere = ∫ u : S2, g u ∂σSphere :=
  (sphereMap_measurePreserving Q).integral_comp
    (sphereMeasurableEquiv Q).measurableEmbedding g

theorem lintegral_comp_sphereMap (Q : R3 ≃ₗᵢ[ℝ] R3) (g : S2 → ℝ≥0∞) :
    ∫⁻ u : S2, g (sphereMap Q u) ∂σSphere = ∫⁻ u : S2, g u ∂σSphere :=
  (sphereMap_measurePreserving Q).lintegral_comp_emb
    (sphereMeasurableEquiv Q).measurableEmbedding g

/-- Great circles have `σSphere`-measure zero. -/
theorem σSphere_greatCircle_eq_zero {n : R3} (hn : n ≠ 0) :
    σSphere {u : S2 | inner ℝ n u.1 = 0} = 0 := by
  unfold σSphere
  rw [Measure.smul_apply, smul_eq_mul]
  suffices h0 : (volume : Measure R3).toSphere {u : S2 | inner ℝ n u.1 = 0} = 0 by
    simp [h0]
  have hmeas : MeasurableSet {u : S2 | inner ℝ n u.1 = 0} :=
    isClosed_eq (continuous_const.inner continuous_subtype_val) continuous_const |>.measurableSet
  rw [Measure.toSphere_apply' _ hmeas]
  have hsub :
      Set.Ioo (0 : ℝ) 1 • ((Subtype.val : S2 → R3) '' {u : S2 | inner ℝ n u.1 = 0}) ⊆
        (Perp n : Set R3) := by
    rintro x ⟨r, _, _, ⟨u, hu, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
    rw [inner_smul_right, hu, mul_zero]
  have hneTop : Perp n ≠ ⊤ := by
    intro htop
    have hmem : n ∈ Perp n := htop ▸ Submodule.mem_top
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hmem
    exact hn (inner_self_eq_zero.mp hmem)
  have hvol0 : (volume : Measure R3) (Perp n : Set R3) = 0 :=
    Measure.addHaar_submodule volume (Perp n) hneTop
  rw [measure_mono_null hsub hvol0, mul_zero]

/-- Given an orthonormal triple `f : Fin 3 → R3`, construct `Q : R3 ≃ₗᵢ[ℝ] R3` mapping `eᵢ ↦ f i`. -/
def linearIsometryEquivOfOrthonormal {f : Fin 3 → R3} (hf : Orthonormal ℝ f) :
    R3 ≃ₗᵢ[ℝ] R3 :=
  let b : OrthonormalBasis (Fin 3) ℝ R3 :=
    (basisOfLinearIndependentOfCardEqFinrank hf.linearIndependent
      (by simp)).toOrthonormalBasis
      (by simpa [coe_basisOfLinearIndependentOfCardEqFinrank] using hf)
  b.repr.symm

lemma linearIsometryEquivOfOrthonormal_apply {f : Fin 3 → R3} (hf : Orthonormal ℝ f) (i : Fin 3) :
    linearIsometryEquivOfOrthonormal hf (stdBasisVec i) = f i := by
  unfold linearIsometryEquivOfOrthonormal stdBasisVec
  dsimp only
  set b : OrthonormalBasis (Fin 3) ℝ R3 :=
    (basisOfLinearIndependentOfCardEqFinrank hf.linearIndependent
      (by simp)).toOrthonormalBasis
      (by simpa [coe_basisOfLinearIndependentOfCardEqFinrank] using hf)
  have hbi : b i = f i := by
    simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
  rw [← hbi]
  apply b.repr.injective
  rw [b.repr.apply_symm_apply]
  ext j
  simp

/-- Every unit vector `w ∈ ℝ³` admits an orthonormal pair `(e1, e2)` in `Perp w`. -/
lemma exists_orthonormalPair_in_perp {w : R3} (hw : ‖w‖ = 1) :
    ∃ e1 e2 : Perp w, IsOrthonormalPair e1 e2 := by
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, norm_zero] at hw
    norm_num at hw
  have hdim : Module.finrank ℝ (Perp w) = 2 := by
    have h1 : Module.finrank ℝ (Submodule.span ℝ ({w} : Set R3)) +
        Module.finrank ℝ (Perp w) = Module.finrank ℝ R3 :=
      Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({w} : Set R3))
    have h2 : Module.finrank ℝ (Submodule.span ℝ ({w} : Set R3)) = 1 :=
      finrank_span_singleton hw0
    have h3 : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
    omega
  let b : OrthonormalBasis (Fin 2) ℝ (Perp w) :=
    (stdOrthonormalBasis ℝ (Perp w)).reindex (finCongr hdim)
  refine ⟨b 0, b 1, ?_, ?_, ?_⟩
  · exact b.orthonormal.1 0
  · exact b.orthonormal.1 1
  · exact b.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)

/-- Orthonormality of `![e1.1, e2.1, w]` given `‖w‖ = 1` and an orthonormal pair `(e1, e2)` in `Perp w`. -/
lemma orthonormal_triple_of_perp {w : R3} (hw : ‖w‖ = 1) {e1 e2 : Perp w}
    (h : IsOrthonormalPair e1 e2) :
    Orthonormal ℝ ![e1.1, e2.1, w] := by
  rcases h with ⟨h1, h2, h12⟩
  have h1w : inner ℝ e1.1 w = 0 := by
    have := (Submodule.mem_orthogonal_singleton_iff_inner_left).mp e1.2
    exact this
  have h2w : inner ℝ e2.1 w = 0 := by
    have := (Submodule.mem_orthogonal_singleton_iff_inner_left).mp e2.2
    exact this
  have hw1 : inner ℝ w e1.1 = 0 := by rw [real_inner_comm, h1w]
  have hw2 : inner ℝ w e2.1 = 0 := by rw [real_inner_comm, h2w]
  have h12' : inner ℝ e1.1 e2.1 = 0 := h12
  have h21' : inner ℝ e2.1 e1.1 = 0 := by rw [real_inner_comm, h12']
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i
    · simpa using h1
    · simpa using h2
    · simpa using hw
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all

/-- Construct `Q : R3 ≃ₗᵢ[ℝ] R3` mapping `(e₁, e₂, e₃) ↦ (e1.1, e2.1, w)`. -/
def linearIsometryEquivOfPerpPair {w : R3} (hw : ‖w‖ = 1) {e1 e2 : Perp w}
    (h : IsOrthonormalPair e1 e2) : R3 ≃ₗᵢ[ℝ] R3 :=
  linearIsometryEquivOfOrthonormal (orthonormal_triple_of_perp hw h)

lemma linearIsometryEquivOfPerpPair_e0 {w : R3} (hw : ‖w‖ = 1) {e1 e2 : Perp w}
    (h : IsOrthonormalPair e1 e2) :
    linearIsometryEquivOfPerpPair hw h (stdBasisVec 0) = e1.1 := by
  simpa [linearIsometryEquivOfPerpPair] using
    linearIsometryEquivOfOrthonormal_apply (orthonormal_triple_of_perp hw h) 0

lemma linearIsometryEquivOfPerpPair_e1 {w : R3} (hw : ‖w‖ = 1) {e1 e2 : Perp w}
    (h : IsOrthonormalPair e1 e2) :
    linearIsometryEquivOfPerpPair hw h (stdBasisVec 1) = e2.1 := by
  simpa [linearIsometryEquivOfPerpPair] using
    linearIsometryEquivOfOrthonormal_apply (orthonormal_triple_of_perp hw h) 1

lemma linearIsometryEquivOfPerpPair_e2 {w : R3} (hw : ‖w‖ = 1) {e1 e2 : Perp w}
    (h : IsOrthonormalPair e1 e2) :
    linearIsometryEquivOfPerpPair hw h (stdBasisVec 2) = w := by
  simpa [linearIsometryEquivOfPerpPair] using
    linearIsometryEquivOfOrthonormal_apply (orthonormal_triple_of_perp hw h) 2

/-- For any unit vector `u₀`, there exists `Q : R3 ≃ₗᵢ[ℝ] R3` sending `e₃ ↦ u₀`. -/
lemma exists_linearIsometryEquiv_e2 {u₀ : R3} (hu : ‖u₀‖ = 1) :
    ∃ Q : R3 ≃ₗᵢ[ℝ] R3, Q (stdBasisVec 2) = u₀ := by
  obtain ⟨e1, e2, h⟩ := exists_orthonormalPair_in_perp hu
  exact ⟨linearIsometryEquivOfPerpPair hu h, linearIsometryEquivOfPerpPair_e2 hu h⟩

/-- Norm of `uVec e1 e2 α` is `1` for an orthonormal pair `(e1, e2)` in `Perp w`. -/
lemma norm_uVec {w : R3} {e1 e2 : Perp w} (h : IsOrthonormalPair e1 e2) (α : ℝ) :
    ‖(uVec e1 e2 α : R3)‖ = 1 := by
  rcases h with ⟨h1, h2, h12⟩
  have hsq : ‖(uVec e1 e2 α : R3)‖ ^ 2 = 1 := by
    rw [uVec, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul]
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have he1 : ‖(e1 : R3)‖ = 1 := h1
    have he2 : ‖(e2 : R3)‖ = 1 := h2
    have hinner : inner ℝ (Real.cos α • (e1 : R3)) (Real.sin α • (e2 : R3)) = 0 := by
      rw [inner_smul_left, inner_smul_right]
      have : inner ℝ (e1 : R3) (e2 : R3) = 0 := h12
      simp [this]
    rw [he1, he2, mul_one, mul_one, hinner, sq_abs, sq_abs]
    nlinarith [Real.sin_sq_add_cos_sq α]
  have hnonneg : 0 ≤ ‖(uVec e1 e2 α : R3)‖ := norm_nonneg _
  nlinarith

/-- `uVec e1 e2 α` viewed as a point of `S2`. -/
def uVecS2 {w : R3} {e1 e2 : Perp w} (h : IsOrthonormalPair e1 e2) (α : ℝ) : S2 :=
  ⟨(uVec e1 e2 α : R3), mem_sphere_zero_iff_norm.mpr (norm_uVec h α)⟩

/-- Norm squared of the orthogonal projection `piW w d` for a unit vector `w`. -/
lemma norm_piW_sq {w : R3} (hw : ‖w‖ = 1) (d : R3) :
    ‖piW w d‖ ^ 2 = ‖d‖ ^ 2 - (inner ℝ w d) ^ 2 := by
  have horth : inner ℝ ((piW w d : Perp w) : R3) (inner ℝ w d • w) = 0 := by
    rw [inner_smul_right]
    have hmem : ((piW w d : Perp w) : R3) ∈ Perp w := (piW w d).2
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hmem
    simp [hmem]
  have hdecomp : d = ((piW w d : Perp w) : R3) + inner ℝ w d • w := by
    have hsub : d - ((piW w d : Perp w) : R3) ∈ (Perp w)ᗮ := by
      simp [piW]
    rw [Submodule.orthogonal_orthogonal] at hsub
    rw [Submodule.mem_span_singleton] at hsub
    rcases hsub with ⟨c, hc⟩
    have hc_eq : c = inner ℝ w d := by
      have h1 : inner ℝ w (d - ((piW w d : Perp w) : R3)) = inner ℝ w (c • w) := by rw [hc]
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hw, one_pow, mul_one] at h1
      have h2 : inner ℝ w ((piW w d : Perp w) : R3) = 0 :=
        (Submodule.mem_orthogonal_singleton_iff_inner_right).mp (piW w d).2
      linarith
    rw [hc_eq] at hc
    rw [hc]
    abel
  have hsq : ‖d‖ ^ 2 = ‖((piW w d : Perp w) : R3)‖ ^ 2 + ‖inner ℝ w d • w‖ ^ 2 := by
    conv_lhs => rw [hdecomp]
    rw [norm_add_sq_real, horth]
    ring
  rw [norm_smul, Real.norm_eq_abs, hw, mul_one, sq_abs] at hsq
  have hnorm_coe : ‖((piW w d : Perp w) : R3)‖ = ‖piW w d‖ := rfl
  rw [hnorm_coe] at hsq
  linarith

end

end Hadwiger3D
