import TensorFit.ArithSteps
import Mathlib.Tactic.Positivity

/-!
# Polynomial bound for the complete trajectory

The circuit starts with access only to the observed tensor. The tape
determines the coordinate start. Every stored output of each mode update
is available within the same bound, including all unmarked slots.
-/

noncomputable section
namespace TensorFit.Arith
open Fintype Four

namespace Cost

def run (n i j k : ℕ) :=
  n * k * 2 + (second n i j + complete n k) + (third n i j + complete n k) +
    (last n j + complete n k)

theorem bound {n r : ℕ} (hr : 0 < r) (hn : max 2 r ≤ n) :
    run n r (2 * r - 1) (8 * r - 1) ≤ 4400 * n ^ 3 * r := by
  by_cases he : r = 1
  · subst r
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
    norm_num [run, second, third, last, mix, mixedSolve, part, solveScale, complete, repair,
      solve, inverse, scan, next, defect]
    apply Int.ofNat_le.mp
    push_cast
    rw [← sub_nonneg]
    ring_nf
    positivity
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show r ≤ n by omega)
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ r by omega)
  rw [show 2 * (2 + e) - 1 = 3 + 2 * e by omega,
    show 8 * (2 + e) - 1 = 15 + 8 * e by omega]
  unfold run second third last mix mixedSolve part solveScale complete repair solve inverse
    scan next defect
  apply Int.ofNat_le.mp
  push_cast
  rw [← sub_nonneg]
  ring_nf
  positivity

end Cost

variable {N I J : Type*} [Fintype N] [Fintype I] [Fintype J]
    [DecidableEq N] [DecidableEq I] [DecidableEq J]
    [Project.Sweep I] [Project.Sweep J]

def Computes (C : Config I J) (S : Start N I) (m : ℕ) :=
  Within (inputs N) m fun t ↦
    Ready t (fun T ↦ (run C S T).x₁) ∧ Ready t (fun T ↦ (run C S T).y₂) ∧
    Ready t (fun T ↦ (run C S T).x₃) ∧ Ready t (fun T ↦ (run C S T).z₄)

theorem computes {C : Config I J} (S : Start N I) (ht : Nodes C) :
    Computes C S (Cost.run (card N) (card I) (card J) (card (Index I J))) := by
  have a := data_inputs N
  obtain ⟨_, t₁, h₁⟩ := a.first C S
  obtain ⟨_, t₂, h₂⟩ := (a.mono t₁.sub).nextY S h₁ ht
  obtain ⟨_, t₃, h₃⟩ := (a.mono (t₁.join t₂).sub).nextX S h₂ ht
  obtain ⟨_, t₄, h₄⟩ := (a.mono ((t₁.join t₂).join t₃).sub).nextZ h₃ (h₂.mono t₃.sub)
  exact ⟨_, ((t₁.join t₂).join t₃).join t₄, h₁.mono ((t₂.join t₃).join t₄).sub,
    h₂.mono (t₃.join t₄).sub, h₃.mono t₄.sub, h₄⟩

variable {n r : ℕ}

theorem slots (hr : 0 < r) :
    card (Index (Fin r) (Fin (2 * r - 1))) = 8 * r - 1 := by
  simp only [Index, Fintype.card_sum, Fintype.card_fin]
  omega

theorem count (hr : 0 < r) (hn : max 2 r ≤ n) (S : Start (Fin n) (Fin r)) :
    Computes (standard hr) S (4400 * n ^ 3 * r) := by
  have h := computes S (nodes hr)
  rw [slots hr, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at h
  exact Within.le h (Cost.bound hr hn)

end TensorFit.Arith
