/- Adapted from openai/math, d8a83e95f2784780115951f4e26343f0de305676,
   lean/OAI/NumberTheory/Beal/Edwards/Verify.lean. Apache License 2.0.
   Local variant for a 2-full Hessian. See adapt.py for changes. -/
module

public import HxSearch

/-!
# Run the checker in the kernel

See Form for context/credits.
-/

@[expose] public section

namespace OAI.NumberTheory.Beal.Edwards.Simple.Search

set_option Elab.async false
set_option maxHeartbeats 3000000

/-- The start is an offset before the first positive index of the interval. -/
noncomputable def batch (l n : ℕ) : Bool := loop n fun i => nonzeroCase (i+l+1)

lemma batch_succ (l n : ℕ) : batch l (n+1) = true ↔
    batch l n = true ∧ nonzeroCase (n+l+1) = true := by
  change Bool.rec false (batch l n) (nonzeroCase (n+l+1)) = true ↔ _
  cases nonzeroCase (n+l+1) <;> simp

lemma join {l n m : ℕ} (a : batch l n = true) (b : batch (l+n) m = true) :
    batch l (n+m) = true := by
  induction m with
  | zero => exact a
  | succ m ih =>
    rw [batch_succ] at b
    rw [←Nat.add_assoc,batch_succ]
    refine ⟨ih b.1,?_⟩
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using b.2

end OAI.NumberTheory.Beal.Edwards.Simple.Search
