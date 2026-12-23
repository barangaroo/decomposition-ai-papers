import TensorFit.FourInput

/-!
# Simultaneous genericity for the four-update method
-/

noncomputable section
namespace TensorFit.Four.Config
open Matrix MeasureTheory Witness

variable {I J E : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (C : Config I J)

lemma test_p : C.P (Input.test I) = diagonal (fun i ↦ -C.c * C.w i) := by
  rw [P]
  simp only [Input.test, Matrix.mul_one, diagonal_mul_diagonal, ← diagonal_smul]
  congr 1
  ext i
  simp

lemma test_mat {Y : Matrix I I ℝ} {v : I → ℝ} {e : I} {d : I → ℝ} {s : ℝ}
    (hY : FrameTest Y) (hd : Witness.Regular d) (hs : s ≠ 0)
    (hv : ∃ z ≠ 0, v = Pi.single e z) :
    FrameTest ((frame (diagonal d) s Y).updateCol e v) := by
  obtain ⟨u, hu, hy⟩ := hY.next hd hs
  obtain ⟨z, hz, hv⟩ := hv
  exact ⟨_, hu.upd e hz, by rw [hy, hv, diagonal_updateCol_single]⟩

omit [Fintype I] in
lemma test_col {Y : Matrix I I ℝ} (hY : FrameTest Y) (e : I) :
    ∃ z ≠ 0, Y.col e = Pi.single e z := by
  obtain ⟨u, hu, rfl⟩ := hY
  exact ⟨u e, hu e, col_diagonal _ _⟩

lemma test_bases (j : J) (hj : 0 < C.t j) :
    IsUnit (C.P (Input.test I)).det ∧ IsUnit (C.mixU (Input.test I) j).det ∧
      IsUnit (C.mixR (Input.test I) j).det := by
  let d : I → ℝ := fun _ ↦ -1 - C.t j
  have hd : Witness.Regular d := fun _ ↦ (sub_neg.mpr ((by norm_num : (-1 : ℝ) < 0).trans hj)).ne
  have he : C.D (Input.test I) j = diagonal d := by
    simp only [D, Input.test, ← diagonal_smul, diagonal_sub]
    congr 1
    ext i
    simp [d]
  have hP : FrameTest (C.P (Input.test I)) :=
    ⟨_, fun i ↦ mul_ne_zero (neg_ne_zero.mpr C.c_pos.ne') (C.w_pos i).ne', C.test_p⟩
  have hQ : FrameTest (C.Q (Input.test I)) :=
    ⟨_, fun _ ↦ one_ne_zero, Input.testQ.trans diagonal_one.symm⟩
  have hu : FrameTest (C.mixU (Input.test I) j) := by
    rw [mixU, fromU, he]
    exact test_mat hQ hd C.c_pos.ne' (test_col hP C.e)
  have hv : ∃ z ≠ 0, C.y (Input.test I) j = Pi.single C.e z := by
    have hY := hu.next (fun _ ↦ (by norm_num : (-1 : ℝ) ≠ 0)) C.a_pos.ne'
    exact test_col hY C.e
  refine ⟨hP.det, hu.det, ?_⟩
  rw [mixR, fromR, he]
  exact (test_mat hP hd C.a_pos.ne' hv).det

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] {f : E → Input I}
    (h : Varies f) (μ : Measure E) [μ.IsAddHaarMeasure]

include h

lemma ae_bases (j : J) (hj : 0 < C.t j) :
    ∀ᵐ w ∂μ, IsUnit (C.mixU (f w) j).det ∧ IsUnit (C.mixR (f w) j).det := by
  obtain ⟨z, hz⟩ := h.onto (Input.test I)
  have hU : IsUnit (f z).U.det := by simp [hz, Input.test]
  have hQ : IsUnit (C.Q (f z)).det := unit_inv (by rwa [det_transpose])
  obtain ⟨hP, h₁, h₂⟩ := C.test_bases j hj
  rw [← hz] at hP h₁ h₂
  have lp : MLines z (fun w ↦ C.P (f w)) :=
    (((h.v z).diag.mul (h.U z)).mul (VLines.const C.w).diag).smul C.c
  have lq : MLines z (fun w ↦ C.Q (f w)) := (h.start hU).q
  have ld : MLines z (fun w ↦ C.D (f w) j) :=
    (h.v z).diag.sub ((h.u z).diag.smul (C.t j))
  have l₁ : MLines z (fun w ↦ C.mixU (f w) j) :=
    (ld.frame C.c lq hQ).update C.e (lp.col C.e)
  have ly := ((h.v z).diag.frame C.a l₁ h₁).col C.e
  have l₂ : MLines z (fun w ↦ C.mixR (f w) j) :=
    (ld.frame C.a lp hP).update C.e ly
  exact (l₁.ae_unit h₁ μ).and (l₂.ae_unit h₂ μ)

/-- Simultaneous regularity under any sufficiently varying parametrization. -/
theorem ae_regular (ht : ∀ j, 0 < C.t j) : ∀ᵐ w ∂μ, C.Regular (f w) := by
  obtain ⟨z, hz⟩ := h.onto (Input.test I)
  have unit := (h.U z).ae_unit (by simp [hz, Input.test]) μ
  have hu : ∀ᵐ w ∂μ, ∀ i, (f w).u i ≠ 0 :=
    ae_all_iff.mpr fun i ↦ (h.u z i).ae_ne (by simp [hz, Input.test]) μ
  have hv : ∀ᵐ w ∂μ, ∀ i, (f w).v i ≠ 0 :=
    ae_all_iff.mpr fun i ↦ (h.v z i).ae_ne (by simp [hz, Input.test]) μ
  have sep : ∀ᵐ w ∂μ, ∀ j i, C.t j ≠ (f w).d i := by
    simp only [ae_all_iff]
    intro j i
    have hi := h.d (z := z) i (by simp [hz, Input.test])
    have hn : C.t j - (f z).d i ≠ 0 := by
      apply sub_ne_zero.mpr
      simp only [hz, Input.test, Input.d, div_one]
      exact ((by norm_num : (-1 : ℝ) < 0).trans (ht j)).ne'
    filter_upwards [((OnLines.const (C.t j)).sub hi).ae_ne hn μ] with w hw
    exact sub_ne_zero.mp hw
  filter_upwards [hu, hv, unit, h.separate μ, sep, h.seeds μ C.e,
    ae_all_iff.mpr (fun j ↦ C.ae_bases h μ j (ht j))] with w u v U d sep seeds bases
  refine ⟨u, v, U, d, sep, ?_, fun i ↦ (seeds i).2, fun j ↦ (bases j).1, fun j ↦ (bases j).2⟩
  intro i
  have hp := (seeds i).1
  simp only [Input.start, Matrix.smul_apply, diagonal_mul, smul_eq_mul, mul_ne_zero_iff] at hp
  rw [P_col]
  exact mul_ne_zero C.c_pos.ne' (mul_ne_zero (v i) hp.2.2)

end TensorFit.Four.Config
