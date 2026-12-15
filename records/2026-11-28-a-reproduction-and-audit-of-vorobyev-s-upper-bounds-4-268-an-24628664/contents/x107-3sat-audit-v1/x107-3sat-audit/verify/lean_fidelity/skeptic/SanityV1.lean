import V1Model
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Algebra.Order.Floor.Semifield

/-! Non-vacuity tests for the v1 model (`V1Model.lean` is a byte-identical copy of
`lit/repo/lean/SatUpper/Model.lean`, compiled against the identical `SatUpper.Local`). -/

open SatUpper

namespace FidelityV1

/-- literal semantics: a clause is NOT violated iff some position j has σ(v j) ≠ sign j,
i.e. the Bool is the *falsifying* value of the variable (sign=false means literal x, sign=true means ¬x). -/
theorem not_violates_iff {n : ℕ} (σ : Assignment n) (c : Clause n) :
    ¬ Violates σ c ↔ ∃ j : Fin 3, σ (c.1.val j) = !(c.2 j) := by
  unfold Violates
  constructor
  · intro h; push_neg at h; obtain ⟨j, hj⟩ := h; exact ⟨j, by cases h1 : σ (c.1.val j) <;> cases h2 : c.2 j <;> simp_all⟩
  · rintro ⟨j, hj⟩ h; have := h j; rw [hj] at this; cases h2 : c.2 j <;> simp_all

theorem satisfiable_iff {n M : ℕ} (F : Formula n M) :
    Satisfiable F ↔ ∃ σ : Assignment n, ∀ i : Fin M, ∃ j : Fin 3, σ ((F i).1.val j) = !((F i).2 j) := by
  unfold Satisfiable Satisfies
  simp only [not_violates_iff]

def idv : {v : Fin 3 → Fin 3 // Function.Injective v} := ⟨id, Function.injective_id⟩

/-- the clause (x0 ∨ x1 ∨ x2): falsifying signs all `false`. -/
def F1 : Formula 3 1 := fun _ => (idv, fun _ => false)

-- (a) a specific satisfiable formula
theorem F1_sat : Satisfiable F1 := ⟨fun _ => true, by unfold Satisfies Violates; decide⟩
-- and the clause forbids exactly the all-false assignment
theorem F1_not_by_false : ¬ Satisfies (fun _ => false) F1 := by unfold Satisfies Violates; decide

/-- all 8 sign patterns on the triple (0,1,2). -/
def allSigns : Fin 8 → (Fin 3 → Bool) := fun i j => (i.val / 2 ^ j.val) % 2 == 1
def F8 : Formula 3 8 := fun i => (idv, allSigns i)

-- (b) the 8 clauses are unsatisfiable
theorem F8_unsat : ¬ Satisfiable F8 := by unfold Satisfiable Satisfies Violates; decide

-- (b') every 7 of them are satisfiable
def F7 (k : Fin 8) : Formula 3 7 := fun i => (idv, allSigns (k.succAbove i))
theorem F7_sat : ∀ k : Fin 8, Satisfiable (F7 k) := by unfold Satisfiable Satisfies Violates; decide

-- (c) exact counts
theorem card_clause (n : ℕ) : Fintype.card (Clause n) = n.descFactorial 3 * 8 := by
  rw [Fintype.card_prod, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _),
    Fintype.card_embedding_eq]
  simp

theorem card_formula (n M : ℕ) : Fintype.card (Formula n M) = (n.descFactorial 3 * 8) ^ M := by
  rw [Fintype.card_fun, card_clause]; simp

example : Fintype.card (Formula 3 1) = 48 := by rw [card_formula]; decide
example : Fintype.card (Formula 3 2) = 2304 := by rw [card_formula]; decide
example : Fintype.card (Clause 2) = 0 := by rw [card_clause]; decide

theorem all_clauses_sat : ∀ c : Clause 3, ∃ σ : Assignment 3, ¬ Violates σ c := by
  unfold Violates; decide

theorem all_sat_1 : ∀ F : Formula 3 1, Satisfiable F := by
  intro F
  obtain ⟨σ, hσ⟩ := all_clauses_sat (F 0)
  exact ⟨σ, fun i => by rw [Subsingleton.elim i 0]; exact hσ⟩

/-- exact: for n=3, M=1 all 48 formulas are satisfiable, probability 1 (not vacuous). -/
theorem prob_3_1 : satisfiabilityProbability 3 1 = 1 := by
  classical
  unfold satisfiabilityProbability
  rw [Finset.filter_true_of_mem (fun F _ => all_sat_1 F), Finset.card_univ]
  apply div_self
  rw [card_formula]; norm_num [Nat.descFactorial]

/-- exact: for n=3, M=2 all 2304 formulas are satisfiable (brute force), probability 1. -/
theorem all_sat_2 : ∀ F : Formula 3 2, Satisfiable F := by
  intro F
  have h : ∀ c d : Clause 3, ∃ σ : Assignment 3, ¬ Violates σ c ∧ ¬ Violates σ d := by
    unfold Violates; decide
  obtain ⟨σ, h0, h1⟩ := h (F 0) (F 1)
  exact ⟨σ, fun i => by fin_cases i <;> assumption⟩

theorem prob_3_2 : satisfiabilityProbability 3 2 = 1 := by
  classical
  unfold satisfiabilityProbability
  rw [Finset.filter_true_of_mem (fun F _ => all_sat_2 F), Finset.card_univ]
  apply div_self
  rw [card_formula]; norm_num [Nat.descFactorial]

/-- n < 3: no legal clauses, 0/0 = 0 in Lean; M = 0: the empty formula is satisfiable. -/
theorem prob_2_1 : satisfiabilityProbability 2 1 = 0 := by
  unfold satisfiabilityProbability
  rw [card_formula]; simp [Nat.descFactorial]
theorem prob_n_0 (n : ℕ) : satisfiabilityProbability n 0 = 1 := by
  classical
  unfold satisfiabilityProbability
  rw [Finset.filter_true_of_mem (fun F _ => ⟨fun _ => false, fun i => i.elim0⟩), Finset.card_univ]
  rw [card_formula]; simp

/-- the Nat-division clause count is exactly floor(4.268 n). -/
theorem clause_count (n : ℕ) : ⌊(4.268 : ℝ) * (n : ℝ)⌋₊ = 1067 * n / 250 := by
  have : (4.268 : ℝ) = 1067 / 250 := by norm_num
  rw [this, div_mul_eq_mul_div, Nat.floor_div_ofNat]
  norm_cast
  rw [Nat.floor_natCast]

example : clauseCount = fun n => 1067 * n / 250 := rfl

end FidelityV1

#print axioms FidelityV1.F8_unsat
#print axioms FidelityV1.F7_sat
#print axioms FidelityV1.prob_3_1
#print axioms FidelityV1.prob_3_2
#print axioms FidelityV1.clause_count
#print SatUpper.satisfiabilityProbability
#print SatUpper.Satisfiable
#print SatUpper.Satisfies
#print SatUpper.Violates
#print SatUpper.Clause
#print SatUpper.Formula
#print SatUpper.Assignment
