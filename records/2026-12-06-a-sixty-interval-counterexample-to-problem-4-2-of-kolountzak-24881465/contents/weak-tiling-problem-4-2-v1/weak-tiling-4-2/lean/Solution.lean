import Solution.Defs
import Solution.NonTiling
import Solution.Corollary2

open MeasureTheory Set ENNReal NNReal

namespace WeakTiling

/-- **Problem 4.2** of Kolountzakis, Lev, and Matolcsi (*Analysis Mathematica* 51(4) (2025),
    1375–1393; `arXiv:2506.23631v2`, §4), matching `FormalConjectures/Paper/WeakTiling.lean`
    with negative resolution (`¬ ∀ ...`). -/
theorem problem_4_2 :
    ¬ ∀ (n : ℕ) (_ : 3 ≤ n) (Ω : Set ℝ)
      (_ : IsUnionOfNIntervals n Ω) (ν : Measure ℝ) (_ : IsWeakTilingMeasure Ω ν),
      ∃ T : Set ℝ, IsProperTiling Ω T :=
  Counterexample.problem_4_2_refutation

end WeakTiling
