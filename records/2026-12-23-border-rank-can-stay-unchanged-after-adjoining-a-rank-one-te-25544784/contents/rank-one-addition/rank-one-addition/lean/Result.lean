import Statement
import Upper
import Obstruction

noncomputable section
namespace RankOneAddition

theorem smaller_exact : BorderEq T 28 := by
  refine ⟨smaller_upper, ?_⟩
  intro s hs
  by_contra! hex
  have hl : s ≤ Fintype.card (Fin 27) := by rw [Fintype.card_fin]; omega
  exact no_short (hs.change hl)

theorem direct_sum : withScalar T = Tplus := by
  funext s p
  rcases p with ⟨_|i,_|j⟩ <;> cases s
  all_goals first | rfl | simp [withScalar,Tplus,plusEntry,T]

theorem theorem_one : TheoremOne := by
  refine ⟨num_slot,num_side,?_,?_,smaller_exact,by rw [direct_sum]; exact bigger_exact⟩
  · intro i p
    unfold T
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  · intro i p q
    rw [← act_eval T i (p,q),← act_eval T i (q,p),block_symm]

theorem counterexample : ¬ScalarAdditive := by
  intro h
  have hbig := h Slot Side T 28 smaller_exact
  have le := hbig.2 28 theorem_one.2.2.2.2.2.1
  exact (by decide : ¬ (28:ℕ) + 1 ≤ 28) le

end RankOneAddition
