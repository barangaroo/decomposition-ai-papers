import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Smoothing arbitrary deterministic coordinates

Derive the density of a finite product of nondegenerate real Gaussian
measures from the one-dimensional density and the product integral.
-/

noncomputable section
namespace TensorFit
open ProbabilityTheory MeasureTheory

variable {ι : Type*} [Fintype ι]

/-- Independent real Gaussian entries, each centered at the prescribed base. -/
def smoothed (base : ι → ℝ) (v : NNReal) : Measure (ι → ℝ) :=
  Measure.pi fun i ↦ gaussianReal (base i) v

instance (base : ι → ℝ) (v : NNReal) : IsProbabilityMeasure (smoothed base v) := by
  unfold smoothed
  infer_instance

theorem smoothed_density (base : ι → ℝ) {v : NNReal} (hv : v ≠ 0) :
    smoothed base v = volume.withDensity
      (fun x ↦ ENNReal.ofReal (∏ i, gaussianPDFReal (base i) v (x i))) := by
  apply Measure.pi_eq
  intro s _
  rw [withDensity_apply']
  let ν : ι → Measure ℝ := fun i ↦ volume.restrict (s i)
  let f (i : ι) := gaussianPDFReal (base i) v
  have hν : (volume : Measure (ι → ℝ)).restrict (Set.univ.pi s) = Measure.pi ν :=
    Measure.restrict_pi_pi (fun _ : ι ↦ (volume : Measure ℝ)) s
  have int : ∀ i, Integrable (f i) (ν i) :=
    fun i ↦ (integrable_gaussianPDFReal (base i) v).restrict
  have nn : ∀ i, 0 ≤ f i := fun i ↦ gaussianPDFReal_nonneg (base i) v
  rw [hν, ← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod int)
    (ae_of_all _ fun x ↦ Finset.prod_nonneg fun i _ ↦ nn i (x i)),
    integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ integral_nonneg (nn i))]
  exact Finset.prod_congr rfl fun i _ ↦ (gaussianReal_apply_eq_integral (base i) hv (s i)).symm

theorem smoothed_ac (base : ι → ℝ) {v : NNReal} (hv : v ≠ 0) :
    smoothed base v ≪ volume := by
  rw [smoothed_density base hv]
  exact withDensity_absolutelyContinuous _ _

end TensorFit
