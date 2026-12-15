import SatUpper.Threshold
/-! Lab audit (X-107), v1 development. -/
#print SatUpper.satisfiabilityProbability
#check @SatUpper.satisfiabilityProbability_4268_tendsto_zero
example : Filter.Tendsto (fun n : ℕ => SatUpper.satisfiabilityProbability n (1067*n/250))
    Filter.atTop (nhds 0) := SatUpper.satisfiabilityProbability_4268_tendsto_zero
#print axioms SatUpper.satisfiabilityProbability_4268_tendsto_zero
#print axioms SatUpper.upperBound_4268
