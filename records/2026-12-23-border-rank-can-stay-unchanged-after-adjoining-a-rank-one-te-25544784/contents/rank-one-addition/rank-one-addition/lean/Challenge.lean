import Literal

/-!
# Public interface

The two core equalities are checked against direct coordinate masks and the
closure of sums of unrestricted products. The remaining examples give the
partial symmetry of the approximations and the partner formulas.
-/

noncomputable section
open Filter Topology RankOneAddition

example :
    (Approximable mask 28 ∧ ∀ n, Approximable mask n → 28 ≤ n) ∧
    (Approximable (withScalar mask) 28 ∧ ∀ n, Approximable (withScalar mask) n → 28 ≤ n) :=
  literal_rank

example : Fintype.card Slot = 27 ∧ Fintype.card Side = 12 ∧
    (∀ i p, T i p = 0 ∨ T i p = 1) ∧ (∀ i p q, T i (p,q) = T i (q,p)) ∧
    BorderEq T 28 ∧ BorderEq (withScalar T) 28 := theorem_one

example : T ∈ closure (sameSums Slot Side (ZMod 28)) ∧
    withScalar T ∈ closure (sameSums (Option Slot) (Option Side) (ZMod 28)) := same_factors

example : ¬ScalarAdditive := counterexample

example : ∃ A : Three Slot Side Side, br A = 28 ∧ br (withScalar A) = br A :=
  rank_one_question

example {A C E : Type} [Fintype A] [Fintype C] [Fintype E] (s : Three A C E) (hs : s ≠ 0) :
    br (sum3 T s) < br T + br s := strictly_subadditive s hs

example {A C E : Type} [Fintype A] [Fintype C] [Fintype E]
    (s : Three A C E) (hs : s ≠ 0) (k : ℕ) (hk : 0 < k) :
    br (copies s k) ≤ 27*k + br s ∧ 27*k + br s < k * br T + br s ∧
    (flat s = br s → br (copies s k) = 27*k + br s) :=
  partner_formula s hs k hk

example (k n : ℕ) (hn : 0 < n) : br (copies (diagT n) k) = 27*k+n :=
  diagonal_formula k n hn

example : Tendsto (fun k : ℕ => (br (copies (diagT 0) k) : ℝ) / k) atTop (𝓝 27) := limit_law

#print axioms RankOneAddition.literal_rank
#print axioms RankOneAddition.theorem_one
#print axioms RankOneAddition.bigger_exact
#print axioms RankOneAddition.no_short
#print axioms RankOneAddition.same_factors
#print axioms RankOneAddition.counterexample
#print axioms RankOneAddition.rank_one_question
#print axioms RankOneAddition.strictly_subadditive
#print axioms RankOneAddition.partner_formula
#print axioms RankOneAddition.diagonal_formula
#print axioms RankOneAddition.limit_law
