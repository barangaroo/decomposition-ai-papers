import Obstruction
import Plane

/-!
# Audited local statements

The explicit types below are checked against the three proved declarations.
The tensors, grid columns, three placements and finite list sums are defined in Grids.
-/

namespace TwoGrids

variable {K : Type*} [Field K]

/-- The local obstruction for the rational example. -/
example (two : (2 : K) ≠ 0) (x : Vec K) (l : List (Label × Vec K × K)) :
    cube x ≠ purePart 1 1 1 + correction l :=
  no_cube two x l

/-- A necessary condition for the weighted family to reduce to a single cube. -/
example (two : (2 : K) ≠ 0) {c₀ c₁ c₂ : K}
    (h₀ : c₀ ≠ 0) (h₁ : c₁ ≠ 0) (h₂ : c₂ ≠ 0)
    (x : Vec K) (l : List (Label × Vec K × K))
    (e : cube x = purePart c₀ c₁ c₂ + correction l) :
    c₁ ^ 2 = 9 * c₀ ^ 2 ∨ c₂ ^ 2 = 9 * c₀ ^ 2 :=
  ratios_of_cube two h₀ h₁ h₂ x l e

/-- The obstruction with one fixed grid factor and a repeated arbitrary factor. -/
example (two : (2 : K) ≠ 0) {c₀ c₁ c₂ : K}
    (h₁ : c₁ ≠ 0) (h₂ : c₂ ≠ 0) (j : Label) (x : Vec K) (l : List (Label × Vec K × K)) :
    adjoin (grid j) x ≠ purePart c₀ c₁ c₂ + correction l :=
  no_grid_square_product two h₁ h₂ j x l

#print axioms no_cube
#print axioms ratios_of_cube
#print axioms no_grid_square_product

end TwoGrids
