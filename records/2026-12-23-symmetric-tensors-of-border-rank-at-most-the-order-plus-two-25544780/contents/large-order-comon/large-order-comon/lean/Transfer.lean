import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Function.Iterate

/-!
# Transfer between slots

This file proves a conditional identity for functions on tuples. It does not
use a notion of tensor rank. Each operator is the action of one argument at x
in place of a reference argument e. The space of functions is parametrized by W.
-/

namespace SlotTransfer

open Function

variable {I X W K : Type*} [DecidableEq I]

/-- Data at one testing input, with all operators acting on the same space. -/
structure System (I X W K : Type*) [DecidableEq I] where
  ev : W → (I → X) → K
  e : X
  x : X
  T : W
  op : I → W → W
  good : I → Prop
  link : I → I → Prop
  neq : ∀ {i j}, link i j → i ≠ j
  source : ∀ {i j}, link i j → good i
  cover : ∀ j, ∃ i, link i j
  connect : ∀ {i j}, good i → good j →
    i = j ∨ link i j ∨ link j i ∨ ∃ k, link k i ∧ link k j
  inject : ∀ {i}, good i → ∀ u v,
    (∀ a, ev u (update a i e) = ev v (update a i e)) → u = v
  lift : ∀ {i}, good i → ∀ w a,
    ev w (update a i x) = ev (op i w) (update a i e)
  test : ∀ {i j}, link i j → ∀ u v,
    (∀ a, ev u (update (update a i e) j x) = ev v (update (update a i e) j e)) →
      ∀ a, ev u (update a j x) = ev v (update a j e)
  symm : ∀ {i j : I}, i ≠ j → ∀ a,
    ev T (update (update a i e) j x) = ev T (update (update a i x) j e)

namespace System

variable (S : System I X W K)

/-- A test in i transports replacement in j through every iterate in i. -/
theorem along_link {i j : I} (h : S.link i j) (k : ℕ) (a : I → X) :
    S.ev ((S.op i)^[k] S.T) (update a j S.x) =
      S.ev ((S.op i)^[k+1] S.T) (update a j S.e) := by
  have hij := S.neq h
  have hi := S.source h
  induction k generalizing a with
  | zero =>
    change S.ev S.T (update a j S.x) = S.ev (S.op i S.T) (update a j S.e)
    apply S.test h
    intro b
    rw [S.symm hij, update_comm hij, S.lift hi, update_comm hij.symm]
  | succ k ih =>
    apply S.test h
    intro b
    rw [update_comm hij, update_comm hij,
      iterate_succ_apply' (S.op i) (k + 1), iterate_succ_apply' (S.op i) k]
    rw [← S.lift hi, ← S.lift hi, update_comm hij.symm, update_comm hij.symm]
    simpa only [iterate_succ_apply'] using ih (update b i S.x)

/-- Injectivity at a good endpoint makes the two operator orbits agree. -/
theorem same_link {i j : I} (h : S.link i j) (hj : S.good j) (k : ℕ) :
    (S.op i)^[k] S.T = (S.op j)^[k] S.T := by
  induction k with
  | zero => rfl
  | succ k ih =>
    apply S.inject hj
    intro a
    rw [← S.along_link h k, ih, S.lift hj, iterate_succ_apply' (S.op j) k]

theorem same_orbit {i j : I} (hi : S.good i) (hj : S.good j) (k : ℕ) :
    (S.op i)^[k] S.T = (S.op j)^[k] S.T := by
  rcases S.connect hi hj with h | h | h | ⟨l, hl, hr⟩
  · rw [h]
  · exact S.same_link h hj k
  · exact (S.same_link h hi k).symm
  · exact (S.same_link hl hi k).symm.trans (S.same_link hr hj k)

/-- A single chosen operator effects replacement in every slot. -/
theorem replace {i : I} (hi : S.good i) (j : I) (k : ℕ) (a : I → X) :
    S.ev ((S.op i)^[k] S.T) (update a j S.x) =
      S.ev ((S.op i)^[k+1] S.T) (update a j S.e) := by
  obtain ⟨l, hl⟩ := S.cover j
  rw [S.same_orbit hi (S.source hl) k, S.same_orbit hi (S.source hl) (k+1)]
  exact S.along_link hl k a

private def args (J : Finset I) : I → X := fun j => if j ∈ J then S.x else S.e

private theorem remove {i : I} (hi : S.good i) (J : Finset I) (k : ℕ) :
    S.ev ((S.op i)^[k] S.T) (args S J) =
      S.ev ((S.op i)^[k+J.card] S.T) (fun _ => S.e) := by
  induction J using Finset.induction_on generalizing k with
  | empty => unfold args
             simp
  | @insert j J hj ih =>
    have a : args S (insert j J) = update (args S J) j S.x := by
      funext l
      by_cases h : l = j
      · subst l
        simp [args]
      · simp [args, h]
    have b : update (args S J) j S.e = args S J := by
      funext l
      by_cases h : l = j
      · subst l
        simp [args, hj]
      · simp [h]
    rw [a, S.replace hi, b, ih (k+1), Finset.card_insert_of_notMem hj]
    rw [Nat.add_right_comm k 1 J.card, Nat.add_assoc]

/-- Diagonal evaluation by iterating one good slot as many times as there are slots. -/
theorem diagonal [Fintype I] {i : I} (hi : S.good i) :
    S.ev S.T (fun _ => S.x) =
      S.ev ((S.op i)^[Fintype.card I] S.T) (fun _ => S.e) := by
  have z : args S Finset.univ = fun _ => S.x := by funext j; simp [args]
  simpa only [z, Finset.card_univ, Nat.zero_add, iterate_zero_apply] using S.remove hi Finset.univ 0

end System

end SlotTransfer
