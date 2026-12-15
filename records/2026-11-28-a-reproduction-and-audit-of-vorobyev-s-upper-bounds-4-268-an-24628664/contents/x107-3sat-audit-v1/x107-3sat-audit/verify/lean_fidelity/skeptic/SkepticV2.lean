import SatFinal.Endpoint
import Mathlib.Algebra.Order.Floor.Semifield

/-! Skeptic re-check of the v2 final theorem.
Independent restatement written from the mathematical model, with NO reference to the
author's names `Satisfiable`, `Violates`, `forget`, `LegalFormula`, `satisfiabilityProbability`:
  * a clause is a map  Fin 3 → Fin n × Bool  whose variable part is injective;
  * bit b at position j encodes the literal  x if b = false,  ¬x if b = true  (convention A),
    i.e. the literal is TRUE under σ iff σ x ≠ b;
  * the clause count is the real floor ⌊(853357/200000)·n⌋₊;
  * probability = #satisfiable M-tuples / #M-tuples.
We also restate with the opposite sign convention B (bit = true means positive literal) and prove
the two probabilities equal, so the theorem does not depend on the reading of the Bool. -/

namespace Skeptic

abbrev LC (n : ℕ) := {c : Fin 3 → Fin n × Bool // Function.Injective (fun j => (c j).1)}

/-- convention A: literal true iff σ x ≠ b -/
def SatA {n M : ℕ} (F : Fin M → LC n) : Prop :=
  ∃ σ : Fin n → Bool, ∀ i : Fin M, ∃ j : Fin 3, σ ((F i).1 j).1 ≠ ((F i).1 j).2

/-- convention B: literal true iff σ x = b -/
def SatB {n M : ℕ} (F : Fin M → LC n) : Prop :=
  ∃ σ : Fin n → Bool, ∀ i : Fin M, ∃ j : Fin 3, σ ((F i).1 j).1 = ((F i).1 j).2

open Classical in
noncomputable def probA (n M : ℕ) : ℝ :=
  ((Finset.univ.filter (fun F : Fin M → LC n => SatA F)).card : ℝ) /
    (Fintype.card (Fin M → LC n) : ℝ)

open Classical in
noncomputable def probB (n M : ℕ) : ℝ :=
  ((Finset.univ.filter (fun F : Fin M → LC n => SatB F)).card : ℝ) /
    (Fintype.card (Fin M → LC n) : ℝ)

theorem probA_eq (n M : ℕ) : probA n M = SatKUpper.Model.satisfiabilityProbability 3 n M := by
  classical
  unfold probA SatKUpper.Model.satisfiabilityProbability
  congr 2
  congr 1
  apply Finset.filter_congr
  intro F _
  unfold SatA SatKUpper.Model.Satisfiable SatKUpper.Model.forget SatKUpper.Model.Violates
  simp only [not_forall]

/-- flip every sign -/
def flipC {n : ℕ} (c : LC n) : LC n :=
  ⟨fun j => ((c.1 j).1, !(c.1 j).2), c.2⟩

def flipE (n M : ℕ) : (Fin M → LC n) ≃ (Fin M → LC n) where
  toFun F i := flipC (F i)
  invFun F i := flipC (F i)
  left_inv F := by funext i; simp [flipC]
  right_inv F := by funext i; simp [flipC]

theorem satA_iff_satB_flip {n M : ℕ} (F : Fin M → LC n) : SatA F ↔ SatB (flipE n M F) := by
  unfold SatA SatB flipE flipC
  simp only [Equiv.coe_fn_mk]
  apply exists_congr; intro σ; apply forall_congr'; intro i; apply exists_congr; intro j
  cases σ ((F i).1 j).1 <;> cases ((F i).1 j).2 <;> simp

theorem probA_eq_probB (n M : ℕ) : probA n M = probB n M := by
  classical
  unfold probA probB
  congr 2
  apply Finset.card_equiv (flipE n M)
  intro F
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact satA_iff_satB_flip F

/-- The v2 claim, restated independently (convention A, real floor). -/
theorem v2_independent :
    Filter.Tendsto (fun n : ℕ => probA n ⌊(853357 / 200000 : ℝ) * (n : ℝ)⌋₊) Filter.atTop (nhds 0) := by
  have h := SatFinal.satisfiabilityProbability_tendsto_zero
  have hc : ∀ n : ℕ, ⌊(853357 / 200000 : ℝ) * (n : ℝ)⌋₊ = 853357 * n / 200000 := by
    intro n
    rw [div_mul_eq_mul_div, Nat.floor_div_ofNat]
    norm_cast
    rw [Nat.floor_natCast]
  simp only [hc, probA_eq]
  exact h

/-- Same with convention B, i.e. the sign convention is irrelevant. -/
theorem v2_independent_B :
    Filter.Tendsto (fun n : ℕ => probB n ⌊(4.266785 : ℝ) * (n : ℝ)⌋₊) Filter.atTop (nhds 0) := by
  have h4 : (4.266785 : ℝ) = 853357 / 200000 := by norm_num
  simp only [h4, ← probA_eq_probB]
  exact v2_independent

/-- Non-vacuity for every n ≥ 3: a single legal clause is always satisfiable, so P(n,1) = 1. -/
theorem probA_one (n : ℕ) (hn : 3 ≤ n) : probA n 1 = 1 := by
  classical
  unfold probA
  have hall : ∀ F : Fin 1 → LC n, SatA F := by
    intro F
    refine ⟨fun _ => !((F 0).1 0).2, fun i => ⟨0, ?_⟩⟩
    rw [Subsingleton.elim i 0]
    cases ((F 0).1 0).2 <;> simp
  rw [Finset.filter_true_of_mem (fun F _ => hall F), Finset.card_univ]
  apply div_self
  have : Nonempty (LC n) := ⟨⟨fun j => (⟨j.val, by omega⟩, false), by
    intro a b h; simp only [Fin.mk.injEq] at h; exact Fin.ext h⟩⟩
  exact_mod_cast (Fintype.card_pos (α := Fin 1 → LC n)).ne'

/-- Non-vacuity in the other direction: with n = 3 and 8 clauses the probability is strictly
between 0 and 1 (an unsatisfiable 8-tuple exists, and a satisfiable one exists). -/
def allSigns : Fin 8 → (Fin 3 → Bool) := fun i j => (i.val / 2 ^ j.val) % 2 == 1
def cl (s : Fin 3 → Bool) : LC 3 := ⟨fun j => (j, s j), fun a b h => by simpa using h⟩
def U8 : Fin 8 → LC 3 := fun i => cl (allSigns i)
def S8 : Fin 8 → LC 3 := fun _ => cl (fun _ => false)

theorem U8_unsat : ¬ SatA U8 := by unfold SatA U8 cl allSigns; decide
theorem S8_sat : SatA S8 := ⟨fun _ => true, fun _ => ⟨0, by simp [S8, cl]⟩⟩

theorem ratio_lt_one {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] (x : α)
    (hx : ¬ p x) : ((Finset.univ.filter p).card : ℝ) / (Fintype.card α : ℝ) < 1 := by
  have h0 : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨x⟩
  rw [div_lt_one (Nat.cast_pos.mpr h0)]
  have hss : Finset.univ.filter p ⊂ Finset.univ :=
    Finset.filter_ssubset.mpr ⟨x, Finset.mem_univ _, hx⟩
  have hlt := Finset.card_lt_card hss
  rw [Finset.card_univ] at hlt
  exact Nat.cast_lt.mpr hlt

theorem ratio_pos {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] (x : α)
    (hx : p x) : 0 < ((Finset.univ.filter p).card : ℝ) / (Fintype.card α : ℝ) := by
  have h0 : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨x⟩
  have hm : x ∈ Finset.univ.filter p := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
  exact div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, hm⟩)) (Nat.cast_pos.mpr h0)

theorem probA_3_8_lt_one : probA 3 8 < 1 := by
  classical
  unfold probA
  exact ratio_lt_one _ U8 U8_unsat

theorem probA_3_8_pos : 0 < probA 3 8 := by
  classical
  unfold probA
  exact ratio_pos _ S8 S8_sat

/-- concrete clause counts -/
example : 853357 * 1000 / 200000 = 4266 := by norm_num
example : ⌊(4.266785 : ℝ) * (1000000 : ℕ)⌋₊ = 4266785 := by norm_num [Nat.floor_eq_iff]

end Skeptic

#check @Skeptic.v2_independent
#print axioms Skeptic.v2_independent
#print axioms Skeptic.v2_independent_B
#print axioms Skeptic.probA_one
#print axioms Skeptic.probA_3_8_lt_one
#print axioms Skeptic.probA_3_8_pos
#print axioms SatFinal.satisfiabilityProbability_tendsto_zero
