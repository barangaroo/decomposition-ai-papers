import TensorFit.Lines
import TensorFit.Witness

/-!
# Rationality of the frame calculations on lines
-/

namespace TensorFit
open Matrix MeasureTheory

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {z : E} {M N : E → Matrix I I ℝ} {u v : E → I → ℝ}

/-- Vector of scalar expressions rational on every line through the test point. -/
def VLines (z : E) (v : E → I → ℝ) : Prop := ∀ i, OnLines z (fun w ↦ v w i)

/-- Matrix of scalar expressions rational on every line through the test point. -/
def MLines (z : E) (M : E → Matrix I I ℝ) : Prop := ∀ i j, OnLines z (fun w ↦ M w i j)

lemma VLines.const (a : I → ℝ) : VLines z (fun _ ↦ a) := fun i ↦ OnLines.const (a i)

lemma VLines.smul (h : VLines z v) (b : ℝ) : VLines z (fun w ↦ b • v w) :=
  fun i ↦ (OnLines.const b).mul (h i)

lemma VLines.outer (hu : VLines z u) (hv : VLines z v) :
    MLines z (fun w ↦ vecMulVec (u w) (v w)) :=
  fun i j ↦ (hu i).mul (hv j)

lemma VLines.diag [DecidableEq I] (hu : VLines z u) :
    MLines z (fun w ↦ diagonal (u w)) := by
  intro i j
  by_cases h : i = j
  · simpa only [h, diagonal_apply_eq] using hu j
  simp only [diagonal_apply_ne _ h]
  exact OnLines.const 0

namespace MLines

lemma col (h : MLines z M) (e : I) : VLines z (fun w ↦ (M w).col e) := fun i ↦ h i e

lemma tr (h : MLines z M) : MLines z (fun w ↦ (M w)ᵀ) := fun i j ↦ h j i

lemma add (h : MLines z M) (k : MLines z N) : MLines z (fun w ↦ M w + N w) :=
  fun i j ↦ (h i j).add (k i j)

lemma sub (h : MLines z M) (k : MLines z N) : MLines z (fun w ↦ M w - N w) :=
  fun i j ↦ (h i j).sub (k i j)

lemma smul (h : MLines z M) (b : ℝ) : MLines z (fun w ↦ b • M w) :=
  fun i j ↦ (OnLines.const b).mul (h i j)

lemma update [DecidableEq I] (h : MLines z M) (e : I) (k : VLines z v) :
    MLines z (fun w ↦ (M w).updateCol e (v w)) := by
  intro i j
  simp only [updateCol_apply]
  by_cases hj : j = e
  · simpa only [ite_eq_left hj] using k i
  simpa only [ite_eq_right hj] using h i j

variable [Fintype I]

lemma mul (h : MLines z M) (k : MLines z N) : MLines z (fun w ↦ M w * N w) := by
  intro i j
  simp only [mul_apply]
  exact OnLines.sum _ (fun l ↦ (h i l).mul (k l j))

variable [DecidableEq I]

lemma det (h : MLines z M) : OnLines z (fun w ↦ (M w).det) := by
  simp only [det_apply']
  refine OnLines.sum _ (fun s ↦ (OnLines.const _).mul ?_)
  exact OnLines.prod _ (fun i ↦ h (s i) i)

lemma adj (h : MLines z M) : MLines z (fun w ↦ (M w).adjugate) := by
  intro i j
  simp only [adjugate_apply]
  apply MLines.det
  intro k l
  simp only [updateRow_apply]
  by_cases hk : k = j
  · simp only [ite_eq_left hk]
    exact OnLines.const _
  simpa only [ite_eq_right hk] using h k l

lemma inv (h : MLines z M) (hM : IsUnit (M z).det) : MLines z (fun w ↦ (M w)⁻¹) := by
  intro i j
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact (h.det.inv hM.ne_zero).mul (h.adj i j)

lemma frame (h : MLines z M) (c : ℝ) (k : MLines z N) (hN : IsUnit (N z).det) :
    MLines z (fun w ↦ TensorFit.frame (M w) c (N w)) :=
  (h.mul (k.tr.inv (by simpa using hN))).smul c

lemma ae_unit [BorelSpace E] [FiniteDimensional ℝ E] (h : MLines z M)
    (hM : IsUnit (M z).det) (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∀ᵐ w ∂μ, IsUnit (M w).det := by
  simpa only [isUnit_iff_ne_zero] using h.det.ae_ne hM.ne_zero μ

end MLines

lemma VLines.ae_ne [BorelSpace E] [FiniteDimensional ℝ E] (h : VLines z v)
    (hv : v z ≠ 0) (μ : Measure E) [μ.IsAddHaarMeasure] : ∀ᵐ w ∂μ, v w ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  filter_upwards [(h i).ae_ne hi μ] with w hw
  exact fun he ↦ hw (congrFun he i)

end TensorFit
