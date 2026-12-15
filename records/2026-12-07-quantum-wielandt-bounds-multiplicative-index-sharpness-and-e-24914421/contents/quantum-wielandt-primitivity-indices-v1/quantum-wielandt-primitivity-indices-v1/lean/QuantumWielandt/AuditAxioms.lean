import QuantumWielandt

/-!
# Axiom & Statement Audit for `QuantumWielandt`

Verifies that every main theorem in Theorems 1–3 depends exclusively on the standard Lean 4 core
axioms (`propext`, `Classical.choice`, `Quot.sound`) — zero `sorryAx`, zero `Lean.ofReduceBool` /
`Lean.trustCompiler` (`native_decide`), zero custom axioms.
-/

#print axioms QuantumWielandt.ekblad_laa_2026_counterexample
#print axioms QuantumWielandt.E₂_ρ₂_fixed
#print axioms QuantumWielandt.ρ₂_trace
#print axioms QuantumWielandt.ρ₂_posDef
#print axioms QuantumWielandt.ekblad_line244_trace_mismatch

#print axioms QuantumWielandt.wordProd_orthog_at_D2_minus_D
#print axioms QuantumWielandt.E_D_iter_not_posDef_at_D2_minus_D
#print axioms QuantumWielandt.E_D_iter_posDef_at_D2_minus_D_plus_1
#print axioms QuantumWielandt.theorem2_allD_cptp_primitivity_exact

#print axioms QuantumWielandt.multDomain_Φ_bistoch_iter_iff
#print axioms QuantumWielandt.Φ_bistoch_multDomain_nontrivial
#print axioms QuantumWielandt.Φ_bistoch_multDomain_trivial_at_2D_minus_2
#print axioms QuantumWielandt.theorem3_allD_kappa_eq_2D_minus_2
