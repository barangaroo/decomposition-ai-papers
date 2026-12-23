import TensorFit.FieldOutput
import Mathlib.Data.Rat.Encodable

/-!
# Exact CP rank over the field of the tensor entries

This field restriction concerns the output, not the number of slots used
during optimization. The input tensor has a shorter decomposition over
the real numbers when the latent rank exceeds one. Approximate decompositions are not covered by the bound.
-/

noncomputable section
namespace TensorFit
open Four Symmetry MeasureTheory

variable {N : Type*} {n r : ℕ}

/-- Exact output lengths with every coefficient in the specified field. -/
def lengths (L : Subfield ℝ) (T : Array3 N) : Set ℕ :=
  {k | ∃ X Y Z : Matrix N (Fin k) ℝ, Over L X ∧ Over L Y ∧ Over L Z ∧ T = target X Y Z}

lemma standard_over (hr : 0 < r) (K : Subfield ℝ) (j : Fin (2 * r - 1)) :
    (standard hr).t j ∈ K :=
  K.div_mem (K.add_mem (Over.nat K _) K.one_mem) (K.mul_mem (by simp) (Over.nat K _))

/-- The upper and lower bounds hold on a common probability-one event. -/
theorem optimum (K : Subfield ℝ) [Countable K] (hr : 0 < r) (hn : max 2 r ≤ n)
    (base : Draw (Fin n) (Fin r)) {v : NNReal} (hv : v ≠ 0) :
    ∀ᵐ w ∂smoothed base v,
      IsLeast (lengths (generated K (Start.tensor w)) (Start.tensor w)) (2 * r - 1) ∧
      ∀ S : Start (Fin n) (Fin r), Success (standard hr) S (Start.tensor w) := by
  obtain ⟨⟨S⟩, good⟩ := four_updates hr hn base hv
  have lb := Lower.lower (K := K) S (by simpa using hr) base hv
  filter_upwards [good, lb] with w hw hmin
  let T := Start.tensor w
  obtain ⟨hx, hy, hz⟩ := marks_over (standard hr) S T (over_generated T K)
    (standard_over hr (generated K T))
  refine ⟨⟨⟨_, _, _, hx, hy, hz, marks_fit _ _ _ (hw S)⟩, ?_⟩, hw⟩
  rintro k ⟨X, Y, Z, hX, _, _, he⟩
  simpa only [Fintype.card_fin] using hmin k X Y Z hX he

/-- No extra constants beyond the prime subfield and the entries themselves. -/
theorem tensor_field_rank (hr : 0 < r) (hn : max 2 r ≤ n)
    (base : Draw (Fin n) (Fin r)) {v : NNReal} (hv : v ≠ 0) :
    ∀ᵐ w ∂smoothed base v,
      IsLeast (lengths (generated ⊥ (Start.tensor w)) (Start.tensor w)) (2 * r - 1) := by
  have small : Set.Countable (↑(⊥ : Subfield ℝ) : Set ℝ) := by
    have h : Set.Countable (↑(Rat.castHom ℝ).fieldRange : Set ℝ) := by
      rw [RingHom.coe_fieldRange]
      exact Set.countable_range _
    exact h.mono (show (⊥ : Subfield ℝ) ≤ (Rat.castHom ℝ).fieldRange from bot_le)
  have : Countable (⊥ : Subfield ℝ) := small.to_subtype
  filter_upwards [optimum ⊥ hr hn base hv] with w hw
  exact hw.1

end TensorFit
