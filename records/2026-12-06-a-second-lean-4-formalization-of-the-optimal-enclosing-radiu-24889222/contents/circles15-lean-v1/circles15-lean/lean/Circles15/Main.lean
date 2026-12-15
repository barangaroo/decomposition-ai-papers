/-
The statements of `fifteen_circle_packing_in_circle_bound` and `least_fifteen_circle_packing_in_circle`
restated here are copied from `FormalConjectures/Wikipedia/SquarePacking.lean` (formal-conjectures
commit b1ab51f67039b7e5a8a2836ebc23b9bb90705369), Copyright 2025 The Formal Conjectures Authors,
Apache License 2.0 (https://www.apache.org/licenses/LICENSE-2.0). See NOTICE.
-/
import Circles15.UpperBound
import Circles15.Compositions
import Circles15.AllComps

/-!
# Optimal Packing of 15 Equal Circles in a Circle (Exact Equality Proof)

This module establishes the exact optimal enclosing radius for 15 unit circles in a circle:
$$R_{15} = 1 + \sqrt{6 + \frac{2}{\sqrt{5}} + 4\sqrt{1 + \frac{2}{\sqrt{5}}}},$$
matching verbatim `FormalConjectures/Wikipedia/SquarePacking.lean`:
- `SquarePacking.fifteen_circle_packing_in_circle_bound` (explicit $D_5$-symmetric packing)
- `SquarePacking.least_fifteen_circle_packing_in_circle` (`IsLeast` exact optimality)

Verification uses zero `sorry`, zero `native_decide`, zero custom axioms (standard Lean axioms
`propext`, `Classical.choice`, `Quot.sound` only).
-/

namespace Circles15

open EuclideanGeometry SquarePacking
open scoped NNReal

/-- No 15 centers in `D(0, r15)` can have all pairwise distances strictly greater than `2`. -/
theorem strict_packing_impossible {p : Fin 15 → ℝ²} (hp : IsStrictPacking15 p) : False := by
  rcases extract_canonical_config hp with
    ⟨c, hlen, hsum, ⟨cfg⟩⟩ | ⟨c, hlen, hsum, ⟨cfg⟩⟩ | ⟨c, hlen, hsum, ⟨cfg⟩⟩
  · exact (all_5_10_impossible c hlen hsum).false cfg
  · exact (all_6_9_impossible c hlen hsum).false cfg
  · exact (all_7_8_impossible c hlen hsum).false cfg

end Circles15

namespace SquarePacking

open scoped EuclideanGeometry
open scoped NNReal

/-- Upper bound: 15 unit circles pack into a circle of radius
    `1 + √(6 + 2/√5 + 4√(1 + 2/√5))`. -/
theorem fifteen_circle_packing_in_circle_bound :
    Nonempty (Packing 15 UnitCircle
      (Circle (1 + NNReal.sqrt (6 + 2 / NNReal.sqrt 5 +
        4 * NNReal.sqrt (1 + 2 / NNReal.sqrt 5))))) :=
  Circles15.fifteen_circle_packing_in_circle_bound

/-- Exact optimality (`IsLeast`): the smallest circle containing 15 unit circles has radius
    `1 + √(6 + 2/√5 + 4√(1 + 2/√5))`. -/
theorem least_fifteen_circle_packing_in_circle :
    IsLeast {r : ℝ≥0 | Nonempty (Packing 15 UnitCircle (Circle r))}
      least_fifteen_circle_packing_in_circle.answer := by
  refine ⟨fifteen_circle_packing_in_circle_bound, ?_⟩
  intro r hr
  by_contra hlt
  push Not at hlt
  obtain ⟨p, hp⟩ := Circles15.strict_packing_of_lt hlt hr
  exact Circles15.strict_packing_impossible hp

end SquarePacking
