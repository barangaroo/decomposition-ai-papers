import TensorFit.ArithRun
import TensorFit.Program

/-!
# A program producing all four factor arrays

Every output coordinate has a fixed address. The statement is
simultaneous over all tensor inputs of the prescribed shape.
-/

noncomputable section
namespace TensorFit.Arith
open Four Matrix

variable {N I J : Type*} {m : ℕ}

abbrev Coord (N : Type*) := N × N × N

def inlet (T : Array3 N) (c : Coord N) := T c.1 c.2.1 c.2.2

theorem available (N : Type*) : Program.empty.Supplies inlet (inputs N) := by
  rintro f ⟨c, rfl⟩
  exact ⟨.input c, fun _ ↦ rfl⟩

abbrev Pins (N I J : Type*) (m : ℕ) := N → Index I J → Arg (Coord N) m

def readSlots (p : Program (Coord N) m) (pins : Pins N I J m) (T : Array3 N) :=
  Slots.pack (of fun i j ↦ p.read (pins i j) (inlet T))

theorem read_ready {p : Program (Coord N) m} {s : Pool (Array3 N)}
    {F : Array3 N → Slots N I J} (h : p.Supplies inlet s) (b : Ready s F) :
    ∃ pins : Pins N I J m, ∀ T, readSlots p pins T = F T := by
  have he (i : N) (j : Index I J) :
      ∃ a, ∀ T, p.read a (inlet T) = (F T).flat i j := h.arg (b.flat i j)
  choose pins eq using he
  refine ⟨pins, fun T ↦ ?_⟩
  have he : (of fun i j ↦ p.read (pins i j) (inlet T)) = (F T).flat :=
    Matrix.ext fun i j ↦ eq i j T
  rw [readSlots, he, Slots.pack_flat]

/-- A typed finite program with four simultaneous outputs. -/
structure Implementation (N I J : Type*) where
  steps : ℕ
  code : Program (Coord N) steps
  x₁ : Pins N I J steps
  y₂ : Pins N I J steps
  x₃ : Pins N I J steps
  z₄ : Pins N I J steps

def Implementation.eval (P : Implementation N I J) (T : Array3 N) : Run N I J :=
  ⟨readSlots P.code P.x₁ T, readSlots P.code P.y₂ T,
   readSlots P.code P.x₃ T, readSlots P.code P.z₄ T⟩

variable [Fintype N] [Fintype I] [Fintype J] [DecidableEq N] [DecidableEq I] [DecidableEq J]
    [Project.Sweep I] [Project.Sweep J]

theorem compile {C : Config I J} {S : Start N I} (h : Computes C S m) :
    ∃ P : Implementation N I J, P.code.cost ≤ m ∧ ∀ T, P.eval T = run C S T := by
  obtain ⟨_, tr, a, b, c, d⟩ := h
  obtain ⟨_, p, hp, hs⟩ := (available N).extend tr
  obtain ⟨x, hx⟩ := read_ready hs a
  obtain ⟨y, hy⟩ := read_ready hs b
  obtain ⟨u, hu⟩ := read_ready hs c
  obtain ⟨z, hz⟩ := read_ready hs d
  refine ⟨⟨_, p, x, y, u, z⟩, ?_, ?_⟩
  · simpa only [Program.cost, zero_add] using hp
  intro T
  dsimp only [Implementation.eval]
  rw [hx, hy, hu, hz]

variable {n r : ℕ}

abbrev Algo (n r : ℕ) := Implementation (Fin n) (Fin r) (Fin (2 * r - 1))

theorem compiled (hr : 0 < r) (hn : max 2 r ≤ n) (S : Start (Fin n) (Fin r)) :
    ∃ P : Algo n r, P.code.cost ≤ 4400 * n ^ 3 * r ∧
      ∀ T, P.eval T = run (standard hr) S T ∧ Run.valid (standard hr) S T (P.eval T) := by
  obtain ⟨P, hp, h⟩ := compile (count hr hn S)
  refine ⟨P, hp, fun T ↦ ⟨h T, ?_⟩⟩
  rw [h]
  exact valid_all _ _ _

end TensorFit.Arith
