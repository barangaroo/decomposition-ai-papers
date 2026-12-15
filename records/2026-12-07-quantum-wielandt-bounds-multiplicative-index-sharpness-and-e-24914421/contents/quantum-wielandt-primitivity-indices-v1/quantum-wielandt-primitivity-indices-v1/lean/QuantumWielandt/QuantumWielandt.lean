import QuantumWielandt.Theorem1_EkbladRefutation
import QuantumWielandt.Theorem2_AllD_Primitivity
import QuantumWielandt.Theorem3_AllD_Kappa

/-!
# QuantumWielandt: Core Lean 4 Formalization

Root module aggregating the three exact, sorry-free, axiom-clean Lean 4 formalizations:
1. `QuantumWielandt.Theorem1_EkbladRefutation`:
   Explicit 2-Kraus unital CP / unital Schwarz qubit map `φ₂` refuting Theorems A & B of
   Ekblad (*Linear Algebra Appl.* 731, 2026) with `q(φ₂) = 3 > 2 = 2(2 - 1)^2`, exact
   Perron–Frobenius state `ρ₂`, and exact `sb_Primitivity.tex` L244 trace mismatch.
2. `QuantumWielandt.Theorem2_AllD_Primitivity`:
   For every abstract integer `D ≥ 2`, exact CPTP primitivity index `q(E_D) = D^2 - D + 1`,
   exact faithful Perron–Frobenius state `ρ_D = (2D - 1)⁻¹ (I_D + A_D)(I_D + A_D)ᴴ`,
   alternating dual witness `(u_D, v_D)` annihilating all length-`(D^2 - D)` Kraus words via the
   Frobenius semigroup `⟨D - 1, D⟩`, and strict positivity of `(E_D)^[D^2 - D + 1]` on every
   nonzero positive semidefinite matrix.
3. `QuantumWielandt.Theorem3_AllD_Kappa`:
   For every abstract integer `D ≥ 2`, exact bistochastic channel `Φ_bistoch D`, literal
   iterated multiplicative-domain commutant theorem `multDomain_Φ_bistoch_iter_iff`, strict
   non-triviality for all `m ≤ 2D - 3`, and collapse to `ℂ · I_D` at `m = 2D - 2`, proving
   exact sharpness `κ(Φ_bistoch D) = 2D - 2`.
-/
