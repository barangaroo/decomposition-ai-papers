import SatUpper.Threshold
import Mathlib.Algebra.Order.Floor.Semifield

/-! Skeptic: v1 final theorem, axiom check from the v1 tree's own oleans (lit/repo/lean/.lake),
and an independent restatement (ordered injective triple + bit, literal true iff σ x ≠ bit,
real floor of 4.268 n). -/

namespace SkepticV1

abbrev C (n : ℕ) := {v : Fin 3 → Fin n // Function.Injective v} × (Fin 3 → Bool)

def SatA {n M : ℕ} (F : Fin M → C n) : Prop :=
  ∃ σ : Fin n → Bool, ∀ i : Fin M, ∃ j : Fin 3, σ ((F i).1.1 j) ≠ (F i).2 j

open Classical in
noncomputable def probA (n M : ℕ) : ℝ :=
  ((Finset.univ.filter (fun F : Fin M → C n => SatA F)).card : ℝ) /
    (Fintype.card (Fin M → C n) : ℝ)

theorem probA_eq (n M : ℕ) : probA n M = SatUpper.satisfiabilityProbability n M := by
  classical
  unfold probA SatUpper.satisfiabilityProbability
  congr 2
  congr 1
  apply Finset.filter_congr
  intro F _
  unfold SatA SatUpper.Satisfiable SatUpper.Satisfies SatUpper.Violates
  simp only [not_forall]

theorem v1_independent :
    Filter.Tendsto (fun n : ℕ => probA n ⌊(4.268 : ℝ) * (n : ℝ)⌋₊) Filter.atTop (nhds 0) := by
  have h := SatUpper.satisfiabilityProbability_4268_tendsto_zero
  have hc : ∀ n : ℕ, ⌊(4.268 : ℝ) * (n : ℝ)⌋₊ = 1067 * n / 250 := by
    intro n
    have : (4.268 : ℝ) = 1067 / 250 := by norm_num
    rw [this, div_mul_eq_mul_div, Nat.floor_div_ofNat]
    norm_cast
    rw [Nat.floor_natCast]
  simp only [hc, probA_eq]
  exact h

end SkepticV1

#check @SatUpper.satisfiabilityProbability_4268_tendsto_zero
#print axioms SatUpper.satisfiabilityProbability_4268_tendsto_zero
#print axioms SatUpper.upperBound_4268
#print axioms SkepticV1.v1_independent
