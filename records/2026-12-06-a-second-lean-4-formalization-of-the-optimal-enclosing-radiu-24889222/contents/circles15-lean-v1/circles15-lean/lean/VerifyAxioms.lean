import Circles15.Main

/-!
# Axiom & Statement-Match Audit for `Circles15.Main`

Checks:
1. Exact literal signature of `SquarePacking.fifteen_circle_packing_in_circle_bound` and
   `SquarePacking.least_fifteen_circle_packing_in_circle` matching
   `FormalConjectures/Wikipedia/SquarePacking.lean`.
2. `#print axioms` for both theorems (must be a subset of
   `{propext, Classical.choice, Quot.sound}` — zero `sorryAx`, zero `Lean.ofReduceBool`,
   zero `Lean.trustCompiler`).
-/

open SquarePacking
open scoped EuclideanGeometry NNReal

example :
    Nonempty (Packing 15 UnitCircle
      (Circle (1 + NNReal.sqrt (6 + 2 / NNReal.sqrt 5 +
        4 * NNReal.sqrt (1 + 2 / NNReal.sqrt 5))))) :=
  SquarePacking.fifteen_circle_packing_in_circle_bound

example :
    IsLeast {r : ℝ≥0 | Nonempty (Packing 15 UnitCircle (Circle r))}
      (1 + NNReal.sqrt (6 + 2 / NNReal.sqrt 5 +
        4 * NNReal.sqrt (1 + 2 / NNReal.sqrt 5))) :=
  SquarePacking.least_fifteen_circle_packing_in_circle

example :
    IsLeast {r : ℝ≥0 | Nonempty (Packing 15 UnitCircle (Circle r))}
      SquarePacking.least_fifteen_circle_packing_in_circle.answer :=
  SquarePacking.least_fifteen_circle_packing_in_circle

#print axioms SquarePacking.fifteen_circle_packing_in_circle_bound
#print axioms SquarePacking.least_fifteen_circle_packing_in_circle
