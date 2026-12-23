import Powers

/-!
# Audited statements

Profile and Model specify the assumptions. Their construction for a border
decomposition is an argument in the paper, outside the formal part.
-/

namespace SlotTransfer

variable {I X W K : Type*} [Fintype I] [DecidableEq I]

example (P : Profile I) (j : I) : ∃ i, P.reg {j} i :=
  P.cover j

example (P : Profile I) {i j : I} (hi : P.reg ∅ i) (hj : P.reg ∅ j) :
    i = j ∨ P.reg {j} i ∨ P.reg {i} j ∨ ∃ k, P.reg {i} k ∧ P.reg {j} k :=
  P.connect hi hj

example (D : System I X W K) (i : I) (hi : D.good i) :
    D.ev D.T (fun _ => D.x) =
      D.ev ((D.op i)^[Fintype.card I] D.T) (fun _ => D.e) :=
  D.diagonal hi

variable [Field K] [TopologicalSpace K] [AddCommMonoid X] [Module K X] [TopologicalSpace W]

example (D : Model I X W K)
    (data : ∀ i, D.P.reg ∅ i → Nonempty (D.Sequence i)) :
    (fun x => D.ev D.T (fun _ => x)) ∈ closure
      {f : X → K | ∃ (c : Fin D.P.r → K) (l : Fin D.P.r → X →ₗ[K] K),
        ∀ x, f x = ∑ j, c j * (l j x) ^ Fintype.card I} :=
  D.powers_from_profile data

#print axioms Profile.cover
#print axioms Profile.connect
#print axioms System.diagonal
#print axioms Model.Sequence.weighted
#print axioms Model.Sequence.iterates
#print axioms Model.powers_from_profile

end SlotTransfer

