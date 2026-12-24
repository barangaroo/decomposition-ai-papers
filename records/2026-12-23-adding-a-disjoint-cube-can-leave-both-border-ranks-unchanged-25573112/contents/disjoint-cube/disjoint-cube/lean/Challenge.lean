import Literal

/-!
# Check the main statements against their claimed types

ByCubes allows only sums of actual cubes. Approximable uses three independent
vectors in each summand. The first example sandwiches both ranks in each case.
-/
noncomputable section
open Filter Topology DisjointCube

example :
    (ByCubes T 29 ∧ ∀ n, Approximable T n → 29 ≤ n) ∧
    (ByCubes (withScalar T) 29 ∧ ∀ n, Approximable (withScalar T) n → 29 ≤ n) :=
  literal_rank

example : Fintype.card Side = 28 ∧
    (∀ i p, T i p = 0 ∨ T i p = 1) ∧ IsSym T ∧ IsSym (withScalar T) ∧
    BorderEq T 29 ∧ BorderEq (withScalar T) 29 ∧
    SymEq T 29 ∧ SymEq (withScalar T) 29 := theorem_one

example : ¬ScalarAdditive := counterexample
example : ¬WaringAdditive := waring_counterexample

example : ∃ A : Three Side Side Side, IsSym A ∧ br A = 29 ∧ br (withScalar A) = br A ∧
    SymEq A 29 ∧ SymEq (withScalar A) 29 := rank_one_question

example {A C E : Type} [Fintype A] [Fintype C] [Fintype E] (s : Three A C E) (hs : s ≠ 0) :
    br (sum3 T s) < br T + br s := strictly_subadditive s hs

example {A C E : Type} [Fintype A] [Fintype C] [Fintype E]
    (s : Three A C E) (hs : s ≠ 0) (k : ℕ) (hk : 0 < k) :
    br (copies s k) ≤ 28*k + br s ∧ 28*k + br s < k * br T + br s ∧
    (flat s = br s → br (copies s k) = 28*k + br s) :=
  partner_formula s hs k hk

example (k n : ℕ) (hn : 0 < n) : br (copies (diagT n) k) = 28*k+n :=
  diagonal_formula k n hn

example : Tendsto (fun k : ℕ => (br (copies (diagT 0) k) : ℝ) / k) atTop (𝓝 28) := limit_law

example {A : Type} (s : Tensor ℂ A A) (hs : s ≠ 0) {r : ℕ}
    (hr : SymEq s r) (k : ℕ) (hk : 0 < k) :
    SymLE (copies s k) (28*k+r) ∧ 28*k+r < 29*k+r := waring_partner s hs hr k hk

example (k n : ℕ) (hn : 0 < n) : SymEq (copies (diagT n) k) (28*k+n) :=
  sym_diagonal k n hn

example (k : ℕ) : SymLE (copies (diagT 0) k) (28*k+1) ∧
    ∀ r, SymLE (copies (diagT 0) k) r → 28*k ≤ r := waring_copies k

#print axioms DisjointCube.literal_rank
#print axioms DisjointCube.theorem_one
#print axioms DisjointCube.bigger_exact
#print axioms DisjointCube.no_short
#print axioms DisjointCube.counterexample
#print axioms DisjointCube.waring_counterexample
#print axioms DisjointCube.rank_one_question
#print axioms DisjointCube.strictly_subadditive
#print axioms DisjointCube.partner_formula
#print axioms DisjointCube.diagonal_formula
#print axioms DisjointCube.limit_law
#print axioms DisjointCube.waring_partner
#print axioms DisjointCube.sym_diagonal
#print axioms DisjointCube.waring_copies
