import SatFinal.Endpoint
/-! Lab audit (X-107), written independently of the author's audit_helpers.py. -/
open SatKUpper.Model in
#print satisfiabilityProbability
#check @SatFinal.satisfiabilityProbability_tendsto_zero
-- the statement exactly as the README states it
example : Filter.Tendsto
    (fun n : ℕ => SatKUpper.Model.satisfiabilityProbability 3 n (853357*n/200000))
    Filter.atTop (nhds 0) := SatFinal.satisfiabilityProbability_tendsto_zero
#print axioms SatFinal.satisfiabilityProbability_tendsto_zero
#print axioms SatFinal.Numerics.upperBound_4266785
