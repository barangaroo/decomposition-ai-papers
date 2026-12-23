import Example

/-!
# Statement of the rank-one direct-sum problem

Tensors are arrays over ℂ, flattened only for indexing. A bound is membership
in the closure, for the ordinary topology, of the displayed set of sums.
The universal statement here is restricted to square last two formats.
Its negation implies failure of the statement without that restriction.
-/
noncomputable section
namespace RankOneAddition

def withScalar {I X : Type} (A : Tensor ℂ I X) : Tensor ℂ (Option I) (Option X) :=
  fun s p => match s, p.1, p.2 with
  | some i, some j, some k => A i (j,k)
  | none, none, none => 1
  | _, _, _ => 0

def ScalarAdditive : Prop :=
  ∀ (I X : Type) [Fintype I] [Fintype X] (A : Tensor ℂ I X) (r : ℕ),
    BorderEq A r → BorderEq (withScalar A) (r+1)

def TheoremOne : Prop :=
  Fintype.card Slot = 27 ∧ Fintype.card Side = 12 ∧
  (∀ i p, T i p = 0 ∨ T i p = 1) ∧
  (∀ i p q, T i (p,q) = T i (q,p)) ∧
  BorderEq T 28 ∧ BorderEq (withScalar T) 28

end RankOneAddition
