import TensorFit.Draw
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Finsupp.Encodable

/-!
# Algebraic independence after smoothing

A countable constant field can include any fixed finite list of real
parameters. Polynomial tests over that field are still countable.
-/

noncomputable section
namespace TensorFit
open MeasureTheory MvPolynomial

variable {ι : Type*} [Fintype ι] (K : Subfield ℝ)

lemma onLines_aeval (z : ι → ℝ) (p : MvPolynomial ι K) :
    OnLines z (fun w ↦ aeval w p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [aeval_C]
    exact OnLines.const _
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, aeval_X]
    exact hp.mul (OnLines.coord z i)

omit [Fintype ι] in
lemma nonzero_aeval {p : MvPolynomial ι K} (hp : p ≠ 0) : ∃ z : ι → ℝ, aeval z p ≠ 0 := by
  by_contra! he
  apply hp
  apply MvPolynomial.funext
  intro x
  have h := he (algebraMap K ℝ ∘ x)
  rw [aeval_algebraMap_apply] at h
  apply (algebraMap K ℝ).injective
  simpa using h

lemma poly_countable [Countable K] : Countable (MvPolynomial ι K) := by
  change Countable (AddMonoidAlgebra K (ι →₀ ℕ))
  exact AddMonoidAlgebra.coeff_injective.countable

theorem ae_algebraicIndependent [Countable K] (base : ι → ℝ) {v : NNReal} (hv : v ≠ 0) :
    ∀ᵐ w ∂smoothed base v, AlgebraicIndependent K w := by
  have : Countable (MvPolynomial ι K) := poly_countable K
  simp only [algebraicIndependent_iff]
  rw [ae_all_iff]
  intro p
  by_cases hp : p = 0
  · exact Filter.Eventually.of_forall fun _ _ ↦ hp
  obtain ⟨z, hz⟩ := nonzero_aeval K hp
  have good := (onLines_aeval K z p).ae_ne hz volume
  filter_upwards [(smoothed_ac base hv).ae_le good] with w hw h
  exact (hw h).elim

end TensorFit
