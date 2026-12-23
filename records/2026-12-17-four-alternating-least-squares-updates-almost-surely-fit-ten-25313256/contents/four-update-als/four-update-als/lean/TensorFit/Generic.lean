import TensorFit.Input

/-!
# Almost-everywhere success for arbitrary start coordinates

Use the simultaneous diagonal test for the intermediate inverses.
Use distinct test points for the nonvanishing seed coordinates and
for separation of the poles. No assertion of success at the diagonal
test itself is used or needed.
-/

noncomputable section
namespace TensorFit.Varies
open Matrix MeasureTheory

variable {I E : Type*} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] {f : E → Input I}
    (h : Varies f) (μ : Measure E) [μ.IsAddHaarMeasure]
    {m : ℕ} {t : ℕ → ℝ}

include h

lemma safe (e : I) (ht : ∀ i < m, 0 < t i ∧ t i < 1) :
    ∀ᵐ w ∂μ, ∀ j < m, (((f w).plan e t).run (f w).start j).Safe e (t j) (1 / 2)
      (3 / 8) (1 / 4) ((f w).start.Q.col e) := by
  obtain ⟨z, hz⟩ := h.onto (Input.test I)
  have hs := h.start (z := z) (by simp [hz, Input.test])
  apply SLines.transfer μ hs (e := e) (t := t) (c := 1 / 2) (b := 3 / 8) (a := 1 / 4)
    (v := fun w _ ↦ (f w).start.Q.col e) (fun _ _ ↦ hs.q.col e)
  rw [hz]
  exact Input.testSafe e ht

lemma seeds (e : I) :
    ∀ᵐ w ∂μ, ∀ i, (f w).start.P i e ≠ 0 ∧ (f w).start.Q i e ≠ 0 := by
  rw [ae_all_iff]
  intro i
  let U := (Equiv.swap i e).permMatrix ℝ
  have hU : U i e = 1 := by simp [U, Equiv.Perm.permMatrix]
  have hI : Uᵀ * U = 1 := by
    unfold U
    rw [transpose_permMatrix, ← permMatrix_mul, mul_inv_cancel, permMatrix_one]
  obtain ⟨z, hz⟩ := h.onto ⟨fun _ ↦ 1, fun _ ↦ -1, U⟩
  have unit : IsUnit (f z).U.det := by
    rw [hz, ← isUnit_iff_isUnit_det]
    exact isUnit_of_mul_isUnit_right (show IsUnit (Uᵀ * U) by rw [hI]; exact isUnit_one)
  have hs := h.start unit
  refine ((hs.p i e).ae_ne ?_ μ).and ((hs.q i e).ae_ne ?_ μ)
  · simp only [hz]
    simp only [Input.start, Matrix.smul_apply, diagonal_mul, hU, Input.tilt]
    norm_num
  simp only [hz]
  change Uᵀ⁻¹ i e ≠ 0
  rw [Matrix.inv_eq_right_inv hI, hU]
  exact one_ne_zero

omit [DecidableEq I] in
lemma separate : ∀ᵐ w ∂μ, Function.Injective (f w).d := by
  have pair : ∀ᵐ w ∂μ, ∀ i j, i ≠ j → (f w).d i ≠ (f w).d j := by
    simp only [ae_all_iff]
    intro i j hij
    classical
    obtain ⟨z, hz⟩ := h.onto ⟨fun _ ↦ 1, Pi.single i 1, 0⟩
    have hi := h.d (z := z) i (by simp [hz])
    have hj := h.d (z := z) j (by simp [hz])
    have hn : (f z).d i - (f z).d j ≠ 0 := by simp [hz, Input.d, hij.symm]
    filter_upwards [(hi.sub hj).ae_ne hn μ] with w hw
    exact sub_ne_zero.mp hw
  filter_upwards [pair] with w hw
  exact fun i j hij ↦ by_contra fun hn ↦ hw i j hn hij

omit [DecidableEq I] in
lemma disjoint (ht : ∀ i < m, 0 < t i ∧ t i < 1) :
    ∀ᵐ w ∂μ, ∀ j : Fin m, ∀ i, t j ≠ (f w).d i := by
  simp only [ae_all_iff]
  intro j i
  obtain ⟨z, hz⟩ := h.onto ⟨fun _ ↦ 1, fun _ ↦ 0, 0⟩
  have hi := h.d (z := z) i (by simp [hz])
  have hn : t j - (f z).d i ≠ 0 := by simpa [hz, Input.d] using (ht j j.isLt).1.ne'
  filter_upwards [((OnLines.const (t j)).sub hi).ae_ne hn μ] with w hw
  exact sub_ne_zero.mp hw

/-- All successful-run hypotheses are generic under the input parametrization. -/
theorem regular (e : I) (ht : ∀ i < m, 0 < t i ∧ t i < 1) :
    ∀ᵐ w ∂μ, (f w).Regular e t m := by
  obtain ⟨z, hz⟩ := h.onto (Input.test I)
  have unit := (h.U z).ae_unit (by simp [hz, Input.test]) μ
  have hu : ∀ᵐ w ∂μ, ∀ i, (f w).u i ≠ 0 :=
    ae_all_iff.mpr fun i ↦ (h.u z i).ae_ne (by simp [hz, Input.test]) μ
  have hv : ∀ᵐ w ∂μ, ∀ i, (f w).v i ≠ 0 :=
    ae_all_iff.mpr fun i ↦ (h.v z i).ae_ne (by simp [hz, Input.test]) μ
  have hs : ∀ᵐ w ∂μ, ∀ i, (f w).tilt i ≠ 0 :=
    ae_all_iff.mpr fun i ↦ (h.tilt z i).ae_ne (by norm_num [hz, Input.tilt, Input.test]) μ
  filter_upwards [hu, hv, hs, unit, h.separate μ, h.disjoint μ ht, h.seeds μ e,
    h.safe μ e ht] with w u v s U d sep seeds safe
  exact ⟨u, v, s, U, d, sep, fun i ↦ (seeds i).1, fun i ↦ (seeds i).2, safe⟩

end TensorFit.Varies
