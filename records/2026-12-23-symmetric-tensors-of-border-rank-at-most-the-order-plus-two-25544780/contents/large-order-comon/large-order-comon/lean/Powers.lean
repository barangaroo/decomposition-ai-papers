import Mathlib.Algebra.Field.Defs
import Profile
import Transfer
import Mathlib.Topology.Constructions
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Pointwise convergence to the diagonal

The conclusion here uses the actual closure of functions that are sums
of r weighted powers. The model assumes generic-rank data, the injective tests
and convergent operator and evaluation data from the paper. Their existence
from an ordinary border decomposition is proved in the paper.
-/

namespace SlotTransfer

open Filter Function Topology

variable {I X W K : Type*} [Fintype I] [DecidableEq I]
variable [Field K] [TopologicalSpace K] [AddCommMonoid X] [Module K X] [TopologicalSpace W]

/-- Functions with presentations as r weighted powers of linear forms. -/
def powers (K X : Type*) [Field K] [AddCommMonoid X] [Module K X] (d r : ℕ) : Set (X → K) :=
  {f | ∃ (c : Fin r → K) (l : Fin r → X →ₗ[K] K), ∀ x, f x = ∑ j, c j * (l j x) ^ d}

/-- Linear-algebra hypotheses at the limiting subspaces. -/
structure Model (I X W K : Type*) [Fintype I] [DecidableEq I] where
  P : Profile I
  ev : W → (I → X) → K
  T : W
  e : X
  op : I → X → W → W
  inject : ∀ {i}, P.reg ∅ i → ∀ u v,
    (∀ a, ev u (update a i e) = ev v (update a i e)) → u = v
  lift : ∀ {i}, P.reg ∅ i → ∀ x w a,
    ev w (update a i x) = ev (op i x w) (update a i e)
  test : ∀ {i j}, P.reg {j} i → ∀ x u v,
    (∀ a, ev u (update (update a i e) j x) = ev v (update (update a i e) j e)) →
      ∀ a, ev u (update a j x) = ev v (update a j e)
  symm : ∀ {i j : I}, i ≠ j → ∀ x a,
    ev T (update (update a i e) j x) = ev T (update (update a i x) j e)

namespace Model

variable (D : Model I X W K)

/-- Specialize the system of replacements to a fixed x. -/
def system (x : X) : System I X W K where
  ev := D.ev
  e := D.e
  x := x
  T := D.T
  op i := D.op i x
  good := D.P.reg ∅
  link i j := D.P.reg {j} i
  neq := fun h => by simpa using D.P.outside h
  source := fun h => D.P.mono (Finset.empty_subset _) h
  cover := D.P.cover
  connect := D.P.connect
  inject := D.inject
  lift := fun h => D.lift h x
  test := fun h => D.test h x
  symm := fun h => D.symm h x

/-- Data in common coordinates on the approaching spans for one slot.
No convergence is required of a diagonalizing basis or of the weights. -/
structure Sequence (D : Model I X W K) (i : I) where
  t : ℕ → W
  m : ℕ → X → W → W
  ev : ℕ → W → K
  coord : ℕ → W → Fin D.P.r → K
  scale : ℕ → Fin D.P.r → K
  forms : ℕ → Fin D.P.r → X →ₗ[K] K
  eig : ∀ n x w j, coord n (m n x w) j = coord n w j * forms n j x
  pair : ∀ n w, ev n w = ∑ j, scale n j * coord n w j
  tlim : Tendsto t atTop (𝓝 D.T)
  mlim : ∀ x (u : ℕ → W) w, Tendsto u atTop (𝓝 w) →
    Tendsto (fun n => m n x (u n)) atTop (𝓝 (D.op i x w))
  elim : ∀ (u : ℕ → W) w, Tendsto u atTop (𝓝 w) →
    Tendsto (fun n => ev n (u n)) atTop (𝓝 (D.ev w (fun _ => D.e)))

namespace Sequence

variable {D} {i : I} (A : Sequence D i)

theorem weighted (n d : ℕ) :
    (fun x => A.ev n ((A.m n x)^[d] (A.t n))) ∈ powers K X d D.P.r := by
  refine ⟨fun j => A.scale n j * A.coord n (A.t n) j, A.forms n, ?_⟩
  intro x
  dsimp only
  rw [A.pair]
  apply Finset.sum_congr rfl
  intro j _
  have h : A.coord n ((A.m n x)^[d] (A.t n)) j =
      A.coord n (A.t n) j * (A.forms n j x) ^ d := by
    induction d with
    | zero => simp
    | succ d ih => rw [iterate_succ_apply', A.eig, ih, pow_succ, mul_assoc]
  rw [h, mul_assoc]

theorem iterates (d : ℕ) (x : X) :
    Tendsto (fun n => (A.m n x)^[d] (A.t n)) atTop (𝓝 ((D.op i x)^[d] D.T)) := by
  induction d with
  | zero => exact A.tlim
  | succ d ih =>
    simp only [iterate_succ_apply']
    exact A.mlim x _ _ ih

/-- Given the paper's rank profile, tests and convergent data for a good slot,
the diagonal lies in the closure of sums of the stated number of powers. -/
theorem in_closure (A : Sequence D i) (hi : D.P.reg ∅ i) :
    (fun x => D.ev D.T (fun _ => x)) ∈
      closure (powers K X (Fintype.card I) D.P.r) := by
  apply mem_closure_of_tendsto
    (f := fun (n : ℕ) x => A.ev n ((A.m n x)^[Fintype.card I] (A.t n))) (b := atTop)
  · apply tendsto_pi_nhds.mpr
    intro x
    have h : D.ev D.T (fun _ => x) =
        D.ev ((D.op i x)^[Fintype.card I] D.T) (fun _ => D.e) :=
      (D.system x).diagonal (i := i) hi
    rw [h]
    exact A.elim _ _ (A.iterates _ x)
  · exact Eventually.of_forall fun n => A.weighted n _

end Sequence

/-- No preselected good slot is needed. A sequence is required whenever the
rank profile makes the corresponding test injective on the limiting span. -/
theorem powers_from_profile
    (sequences : ∀ i, D.P.reg ∅ i → Nonempty (Sequence D i)) :
    (fun x => D.ev D.T (fun _ => x)) ∈
      closure (powers K X (Fintype.card I) D.P.r) := by
  have hp := D.P.size
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  obtain ⟨i, hi⟩ := D.P.cover j
  have gi := D.P.mono (Finset.empty_subset _) hi
  obtain ⟨A⟩ := sequences i gi
  exact A.in_closure gi

end Model

end SlotTransfer
