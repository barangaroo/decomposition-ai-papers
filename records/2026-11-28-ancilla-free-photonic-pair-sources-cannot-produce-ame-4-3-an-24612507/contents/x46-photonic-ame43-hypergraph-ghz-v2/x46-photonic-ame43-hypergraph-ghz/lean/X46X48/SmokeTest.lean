import Mathlib.Data.Rat.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

namespace X46X48

/-- Cleared-denominator integer certificate checked in the Lean kernel (`0 native_decide`). -/
theorem smoke_decide_int : ((1 : ℤ) * 4 + 3 * 4 = 16) := by
  decide

/-- Rational arithmetic check via `norm_num`. -/
theorem smoke_rat_norm_num : ((1 : ℚ) / 4 + 3 / 4 = 1) := by
  norm_num

#print axioms smoke_decide_int
#print axioms smoke_rat_norm_num

end X46X48
