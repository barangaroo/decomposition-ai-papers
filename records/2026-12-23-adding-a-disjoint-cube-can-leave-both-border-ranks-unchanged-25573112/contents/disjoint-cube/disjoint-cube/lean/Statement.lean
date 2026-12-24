import Upper

/-!
# Statement of the rank-one direct-sum problem

Tensors are arrays over ℂ, flattened only for indexing. A bound is membership
in the closure, for the ordinary topology, of the displayed set of sums.
Both ranks use the complex numbers with their usual topology. Symmetry uses
the two adjacent transpositions as generators of all permutations.
-/
noncomputable section
namespace DisjointCube

def withScalar {I X : Type} (A : Tensor ℂ I X) : Tensor ℂ (Option I) (Option X) :=
  fun s p => match s, p.1, p.2 with
  | some i, some j, some k => A i (j,k)
  | none, none, none => 1
  | _, _, _ => 0

def IsSym {X : Type} (A : Tensor ℂ X X) :=
  ∀ i j k, A i (j,k) = A j (i,k) ∧ A i (j,k) = A i (k,j)

def ScalarAdditive : Prop :=
  ∀ (X : Type) [Fintype X] (A : Tensor ℂ X X) (r : ℕ),
    IsSym A → BorderEq A r → BorderEq (withScalar A) (r+1)

def WaringAdditive : Prop :=
  ∀ (X : Type) [Fintype X] (A : Tensor ℂ X X) (r : ℕ),
    IsSym A → SymEq A r → SymEq (withScalar A) (r+1)

def TheoremOne : Prop :=
  Fintype.card Side = 28 ∧
  (∀ i p, T i p = 0 ∨ T i p = 1) ∧ IsSym T ∧ IsSym (withScalar T) ∧
  BorderEq T 29 ∧ BorderEq (withScalar T) 29 ∧
  SymEq T 29 ∧ SymEq (withScalar T) 29

end DisjointCube
