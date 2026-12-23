import TensorFit.Unfold

/-!
# A total four-step algorithm, including exceptional tensors

After forming the proposed coefficient array, correct its residual by
a complete least-squares solve. The correction vanishes whenever the
array is already optimal. This version never stops early.
-/

noncomputable section
namespace TensorFit.Four
open Matrix Project MeasureTheory

structure Run (N I J : Type*) where
  x₁ : Slots N I J
  y₂ : Slots N I J
  x₃ : Slots N I J
  z₄ : Slots N I J

variable {I J N : Type*} [Fintype I] [Fintype J] [Fintype N]
    [DecidableEq I] [DecidableEq J] [DecidableEq N]
    (C : Config I J) (S : Start N I) (T : Array3 N)

instance indexDecidableEq : DecidableEq (Index I J) := Classical.typeDecidableEq _

def Run.output (L : Run N I J) := L.x₃.cp L.y₂ L.z₄

/-- All comparisons are to unrestricted changes in one mode at the same width. -/
def Run.valid (L : Run N I J) : Prop :=
  let Y₀ := C.initial S
  let Z₀ : Slots N I J := Slots.tags S
  (∀ X : Slots N I J, loss T (L.x₁.cp Y₀ Z₀) ≤ loss T (X.cp Y₀ Z₀)) ∧
  (∀ Y : Slots N I J, loss T (L.x₁.cp L.y₂ Z₀) ≤ loss T (L.x₁.cp Y Z₀)) ∧
  (∀ X : Slots N I J, loss T (L.x₃.cp L.y₂ Z₀) ≤ loss T (X.cp L.y₂ Z₀)) ∧
  (∀ Z : Slots N I J, loss T L.output ≤ loss T (L.x₃.cp L.y₂ Z))

variable [Sweep I] [Sweep J]

/-- Common completion for any mode, using the corresponding pair of other factors. -/
def complete (D : Matrix N (N × N) ℝ) (X Y B : Slots N I J) : Slots N I J :=
  Slots.pack (repair D (X.fullDesign Y) B.flat)

def nextY (X : Slots N I J) : Slots N I J :=
  complete (unfold2 T) X (Slots.tags S) (C.second S T X)

def nextX (Y : Slots N I J) : Slots N I J :=
  complete (unfold1 T) Y (Slots.tags S) (C.third S T Y)

def nextZ (X Y : Slots N I J) : Slots N I J :=
  complete (unfold3 T) X Y (Slots.finalTags (coefficients T X.mark Y.mark))

def run : Run N I J :=
  let X := C.first S T
  let Y := nextY C S T X
  let X' := nextX C S T Y
  ⟨X, Y, X', nextZ T X' Y⟩

omit [DecidableEq N] [DecidableEq I] [DecidableEq J] in
lemma complete_min (D : Matrix N (N × N) ℝ) (X Y B A : Slots N I J) :
    cost D (X.fullDesign Y) (complete D X Y B).flat ≤ cost D (X.fullDesign Y) A.flat := by
  rw [complete, Slots.flat_pack]
  exact minimizes _ _ _ _

omit [DecidableEq N] [DecidableEq I] [DecidableEq J] in
lemma complete_eq (D : Matrix N (N × N) ℝ) (X Y B : Slots N I J)
    (h : ∀ A : Slots N I J, cost D (X.fullDesign Y) B.flat ≤ cost D (X.fullDesign Y) A.flat) :
    complete D X Y B = B := by
  have h' (M : Matrix N (Index I J) ℝ) :
      cost D (X.fullDesign Y) B.flat ≤ cost D (X.fullDesign Y) M := by
    simpa only [Slots.flat_pack] using h (Slots.pack M)
  rw [complete, unchanged D _ _ h', Slots.pack_flat]

/-- Every tensor yields four complete minimizations, even when all designs are singular. -/
theorem valid_all : Run.valid C S T (run C S T) := by
  dsimp only [Run.valid, Run.output, run]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X
    rw [Slots.cp_tags, Slots.cp_tags]
    exact C.first_min S T X
  · intro Y
    rw [← cost₂, ← cost₂]
    exact complete_min _ _ _ _ _
  · intro X
    rw [← cost₁, ← cost₁]
    exact complete_min _ _ _ _ _
  intro Z
  rw [← cost₃, ← cost₃]
  exact complete_min _ _ _ _ _

def proposed : Run N I J :=
  let X := C.first S T
  let Y := C.second S T X
  let X' := C.third S T Y
  ⟨X, Y, X', Slots.finalTags (coefficients T X'.mark Y.mark)⟩

theorem run_eq (h : Success C S T) : run C S T = proposed C S T := by
  obtain ⟨_, _, _, _, h₂, h₃, h₄, _⟩ := h
  let X := C.first S T
  let Y := C.second S T X
  let X' := C.third S T Y
  have e₂ : nextY C S T X = Y := by
    apply complete_eq
    intro A
    rw [cost₂, cost₂]
    exact h₂ A
  have e₃ : nextX C S T Y = X' := by
    apply complete_eq
    intro A
    rw [cost₁, cost₁]
    exact h₃ A
  have e₄ : nextZ T X' Y = Slots.finalTags (coefficients T X'.mark Y.mark) := by
    apply complete_eq
    intro A
    rw [cost₃, cost₃]
    exact h₄ A
  dsimp only [run, proposed]
  rw [e₂, e₃, e₄]

theorem run_output (h : Success C S T) : (run C S T).output = T := by
  rw [run_eq C S T h]
  exact h.2.2.2.2.2.2.2

theorem run_exact {n r : ℕ} (hr : 0 < r) (hn : max 2 r ≤ n) (base : Draw (Fin n) (Fin r))
    {v : NNReal} (hv : v ≠ 0) :
    ∀ᵐ w ∂smoothed base v, ∀ s : Start (Fin n) (Fin r),
      (run (standard hr) s (Start.tensor w)).output = Start.tensor w := by
  filter_upwards [(four_updates hr hn base hv).2] with w hw s
  exact run_output _ _ _ (hw s)

end TensorFit.Four
