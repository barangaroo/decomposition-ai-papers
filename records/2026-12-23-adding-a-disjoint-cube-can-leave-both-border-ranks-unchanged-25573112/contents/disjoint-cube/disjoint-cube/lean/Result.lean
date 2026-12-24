import Statement
import Obstruction

noncomputable section
namespace DisjointCube

theorem smaller_exact : BorderEq T 29 := by
  refine ⟨smaller_upper.ordinary, ?_⟩
  intro s hs
  by_contra! hex
  have hl : s ≤ Fintype.card (Fin 28) := by rw [Fintype.card_fin]; omega
  exact no_short (hs.change hl)

theorem direct_sum : withScalar T = Tplus := by
  funext s p
  rcases p with ⟨_|i,_|j⟩ <;> cases s <;> rfl

theorem extended_exact : BorderEq (withScalar T) 29 := by
  rw [direct_sum];exact bigger_exact

theorem powers_small : SymEq T 29 :=
  ⟨smaller_upper,fun s h => smaller_exact.2 s h.ordinary⟩

theorem powers_big : SymEq (withScalar T) 29 := by
  rw [direct_sum]
  exact ⟨Fourier.in_closure,fun s h => bigger_exact.2 s h.ordinary⟩

theorem full_symmetry : IsSym T := by
  rintro (i|i) (j|j) (k|k) <;> simp [T,mask,add_comm]

theorem symmetricPlus : IsSym (withScalar T) := by
  rintro (_|i) (_|j) (_|k)
  all_goals first | exact full_symmetry i j k | exact ⟨rfl,rfl⟩

theorem theorem_one : TheoremOne := by
  refine ⟨num_slot, ?_,full_symmetry,symmetricPlus,smaller_exact,
    extended_exact,powers_small,powers_big⟩
  rintro (i|i) ⟨j|j,k|k⟩ <;> simp [T,mask] <;> exact or_iff_not_imp_left.mpr not_not.mp

theorem counterexample : ¬ScalarAdditive := by
  intro h
  have le := (h Side T 29 full_symmetry smaller_exact).2 29 extended_exact.1
  omega

theorem waring_counterexample : ¬WaringAdditive := by
  intro h
  have le := (h Side T 29 full_symmetry powers_small).2 29 powers_big.1
  omega

end DisjointCube
