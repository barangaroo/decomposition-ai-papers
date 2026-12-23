import Conclusions

/-!
# Literal character-mask formulation

Use equality of the two labels' sum with the slice frequency. The
definition here makes no use of the pivot list, a chosen inverse to the
frequency table, or the special coordinates chosen for the proof.
-/
noncomputable section
namespace RankOneAddition

def mask : Tensor ℂ Slot Side
  | .inl h, (.inl i,.inl j) => if b i + b j = freq h then 1 else 0
  | .inr k, (.inr i,.inr j) => if u i + u j = z k then 1 else 0
  | _, _ => 0

theorem mask_eq : mask = T := by
  have h (i j : B) (t : H) : hind (b i + b j) = t ↔ b i + b j = freq t := by
    constructor
    · intro ht
      rw [← ht,freq_sum]
    · intro ht
      rw [ht,hind_freq]
  have hu : ∀ i j k, pen i j = some k ↔ u i + u j = z k := by decide
  have hr (i j : R) (k : Z) :
      (pen i j).map (Sum.inr : Z → Slot) = some (.inr k) ↔ u i + u j = z k := by
    rw [← hu]
    cases pen i j <;> simp
  have he (i j : R) (k : H) :
      (pen i j).map (Sum.inr : Z → Slot) ≠ some (.inl k) := by
    cases pen i j <;> simp
  funext s p
  rcases p with ⟨i|i,j|j⟩ <;> cases s <;> simp [mask,T,entry,h,hr,he]

def Approximable {I X Y : Type} (t : Three I X Y) (n : ℕ) : Prop :=
  t ∈ closure {v | ∃ (a : Fin n → I → ℂ) (x : Fin n → X → ℂ) (y : Fin n → Y → ℂ),
    ∀ i j k, v i (j,k) = ∑ l, a l i * (x l j * y l k)}

theorem direct_iff {I X Y : Type} (t : Three I X Y) (n : ℕ) :
    Approximable t n ↔ le3 t n := by
  have he : {v : Three I X Y | ∃ (a : Fin n → I → ℂ) (x : Fin n → X → ℂ) (y : Fin n → Y → ℂ),
      ∀ i j k, v i (j,k) = ∑ l, a l i * (x l j * y l k)} = sums3 (Fin n) := by
    ext v
    constructor
    · rintro ⟨a,x,y,h⟩
      exact ⟨fun i l => a l i,x,y,fun i p => h i p.1 p.2⟩
    · rintro ⟨a,x,y,h⟩
      exact ⟨fun l i => a i l,x,y,fun i j k => h i (j,k)⟩
  unfold Approximable le3
  rw [he]

theorem literal_rank :
    (Approximable mask 28 ∧ ∀ n, Approximable mask n → 28 ≤ n) ∧
    (Approximable (withScalar mask) 28 ∧ ∀ n, Approximable (withScalar mask) n → 28 ≤ n) := by
  simp only [direct_iff,mask_eq]
  exact ⟨smaller_exact,theorem_one.2.2.2.2.2⟩

theorem rank_one_question :
    ∃ A : Three Slot Side Side, br A = 28 ∧ br (withScalar A) = br A := by
  exact ⟨T,br_single.1,br_single.2.trans br_single.1.symm⟩

end RankOneAddition
