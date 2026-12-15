import SatFinal.Endpoint
import SanityV2

/-! The v2 final theorem, re-elaborated against a statement typed independently here,
then transported to the v1-style probability function and to the real-floor form. -/

-- literal restatement (elaborated here, checked by defeq against the author's constant)
theorem v2_final_restated :
    Filter.Tendsto (fun n : ℕ => SatKUpper.Model.satisfiabilityProbability 3 n (853357*n/200000))
      Filter.atTop (nhds 0) := SatFinal.satisfiabilityProbability_tendsto_zero

-- same limit, with the real floor of 4.266785 n
theorem v2_final_floor :
    Filter.Tendsto (fun n : ℕ => SatKUpper.Model.satisfiabilityProbability 3 n ⌊(4.266785 : ℝ) * n⌋₊)
      Filter.atTop (nhds 0) := by
  simpa only [FidelityV2.clause_count] using v2_final_restated

-- same limit for the SatUpper (v1-style) probability function
theorem v2_final_in_v1_model :
    Filter.Tendsto (fun n : ℕ => SatUpper.satisfiabilityProbability n (853357*n/200000))
      Filter.atTop (nhds 0) := FidelityV2.final_v2_iff_v1_form.mp v2_final_restated

#check @SatFinal.satisfiabilityProbability_tendsto_zero
#print axioms SatFinal.satisfiabilityProbability_tendsto_zero
#print axioms v2_final_floor
#print axioms v2_final_in_v1_model
