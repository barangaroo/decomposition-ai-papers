import SatKUpper.Model
import SatUpper.Model  -- v2 copy; differs from v1 Model.lean only in clauseCount (diff in FIDELITY.md)
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Algebra.Order.Floor.Semifield

/-! Non-vacuity tests for the v2 model `SatKUpper.Model` at k = 3, and an exact proof that
the v2 probability equals the v1 probability for every n and M (same model). -/

open SatKUpper.Model

namespace FidelityV2

/-- the literal semantics: (c j).2 is the falsifying value of variable (c j).1. -/
theorem satisfiable_iff {k n M : ℕ} (F : Formula k n M) :
    Satisfiable F ↔ ∃ σ : Assignment n, ∀ i : Fin M, ∃ j : Fin k, σ (F i j).1 = !(F i j).2 := by
  unfold Satisfiable Violates
  apply exists_congr; intro σ; apply forall_congr'; intro i
  constructor
  · intro h; push_neg at h; obtain ⟨j, hj⟩ := h; exact ⟨j, by cases h1 : σ (F i j).1 <;> cases h2 : (F i j).2 <;> simp_all⟩
  · rintro ⟨j, hj⟩ h; have := h j; rw [hj] at this; cases h2 : (F i j).2 <;> simp_all

def c0 : LegalClause 3 3 := ⟨fun j => (j, false), by decide⟩

def G1 : LegalFormula 3 3 1 := fun _ => c0
theorem G1_sat : Satisfiable (forget G1) := ⟨fun _ => true, by unfold forget G1 c0; decide⟩

def allSigns : Fin 8 → (Fin 3 → Bool) := fun i j => (i.val / 2 ^ j.val) % 2 == 1
def cl (s : Fin 3 → Bool) : LegalClause 3 3 := ⟨fun j => (j, s j), fun a b h => by simpa using h⟩
def G8 : LegalFormula 3 3 8 := fun i => cl (allSigns i)
theorem G8_unsat : ¬ Satisfiable (forget G8) := by
  unfold Satisfiable forget G8 cl; decide
def G7 (k : Fin 8) : LegalFormula 3 3 7 := fun i => cl (allSigns (k.succAbove i))
theorem G7_sat : ∀ k : Fin 8, Satisfiable (forget (G7 k)) := by
  unfold Satisfiable forget G7 cl; decide

/-- legality really is "three distinct variables": a clause repeating a variable is not legal. -/
theorem repeated_var_not_legal :
    ¬ Function.Injective (fun j : Fin 3 => ((fun _ => ((0 : Fin 3), false)) j : Fin 3 × Bool).1) := by
  decide

/-- explicit bijection between v2 legal clauses (k = 3) and v1 clauses. -/
def legalEquiv (n : ℕ) : LegalClause 3 n ≃ SatUpper.Clause n where
  toFun c := (⟨fun j => (c.1 j).1, c.2⟩, fun j => (c.1 j).2)
  invFun d := ⟨fun j => (d.1.1 j, d.2 j), d.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem sat_iff_v1 {n M : ℕ} (F : LegalFormula 3 n M) :
    Satisfiable (forget F) ↔ SatUpper.Satisfiable (fun i => legalEquiv n (F i)) := Iff.rfl

/-- v1 and v2 define literally the same probability, for every n and M (including n < 3). -/
theorem prob_eq_v1 (n M : ℕ) :
    satisfiabilityProbability 3 n M = SatUpper.satisfiabilityProbability n M := by
  classical
  unfold satisfiabilityProbability SatUpper.satisfiabilityProbability
  let E : LegalFormula 3 n M ≃ SatUpper.Formula n M :=
    Equiv.arrowCongr (Equiv.refl _) (legalEquiv n)
  have h1 : (Finset.univ.filter (fun F : LegalFormula 3 n M => Satisfiable (forget F))).card =
      (Finset.univ.filter (fun F : SatUpper.Formula n M => SatUpper.Satisfiable F)).card := by
    apply Finset.card_equiv E
    intro F
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact sat_iff_v1 F
  have h2 : Fintype.card (LegalFormula 3 n M) = Fintype.card (SatUpper.Formula n M) :=
    Fintype.card_congr E
  rw [h1, h2]

theorem card_legalFormula (n M : ℕ) :
    Fintype.card (LegalFormula 3 n M) = (n.descFactorial 3 * 8) ^ M := by
  rw [Fintype.card_congr (Equiv.arrowCongr (Equiv.refl (Fin M)) (legalEquiv n)), Fintype.card_fun,
    Fintype.card_prod, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _),
    Fintype.card_embedding_eq]
  simp

theorem prob_3_1 : satisfiabilityProbability 3 3 1 = 1 := by
  classical
  unfold satisfiabilityProbability
  have hall : ∀ F : LegalFormula 3 3 1, Satisfiable (forget F) := by
    intro F
    have h : ∀ c : LegalClause 3 3, ∃ σ : Assignment 3, ¬ Violates σ c.1 := by
      unfold Violates; decide
    obtain ⟨σ, hσ⟩ := h (F 0)
    exact ⟨σ, fun i => by rw [Subsingleton.elim i 0]; exact hσ⟩
  rw [Finset.filter_true_of_mem (fun F _ => hall F), Finset.card_univ]
  apply div_self
  rw [card_legalFormula]; norm_num [Nat.descFactorial]

theorem clause_count (n : ℕ) : ⌊(4.266785 : ℝ) * (n : ℝ)⌋₊ = 853357 * n / 200000 := by
  have : (4.266785 : ℝ) = 853357 / 200000 := by norm_num
  rw [this, div_mul_eq_mul_div, Nat.floor_div_ofNat]
  norm_cast
  rw [Nat.floor_natCast]

/-- v2's final statement is equivalent to the same limit for the v1 probability function. -/
theorem final_v2_iff_v1_form :
    Filter.Tendsto (fun n : ℕ => satisfiabilityProbability 3 n (853357*n/200000))
      Filter.atTop (nhds 0) ↔
    Filter.Tendsto (fun n : ℕ => SatUpper.satisfiabilityProbability n (853357*n/200000))
      Filter.atTop (nhds 0) := by
  simp only [prob_eq_v1]

/-- `UpperBound 3 α` unfolds to the floor form. -/
example (α : ℝ) : UpperBound 3 α ↔ Filter.Tendsto
    (fun n : ℕ => satisfiabilityProbability 3 n ⌊α * (n : ℝ)⌋₊) Filter.atTop (nhds 0) := Iff.rfl

end FidelityV2

#print axioms FidelityV2.G8_unsat
#print axioms FidelityV2.G7_sat
#print axioms FidelityV2.prob_eq_v1
#print axioms FidelityV2.prob_3_1
#print axioms FidelityV2.clause_count
#print SatKUpper.Model.satisfiabilityProbability
#print SatKUpper.Model.Satisfiable
#print SatKUpper.Model.Violates
#print SatKUpper.Model.forget
#print SatKUpper.Model.LegalClause
#print SatKUpper.Model.LegalFormula
#print SatKUpper.Model.Clause
#print SatKUpper.Model.UpperBound
