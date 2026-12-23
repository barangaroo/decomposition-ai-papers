import TensorFit.FourFinal

/-!
# Four full-mode least-squares updates under arbitrary Gaussian smoothing

The success statement below has no assumptions on the realized input,
on the pivot tests, or on the trajectory. It compares each of the four
new modes with an arbitrary simultaneous change of every slot in that mode.
-/

noncomputable section
namespace TensorFit.Four
open Matrix MeasureTheory

variable {I N J : Type*} [Fintype I] [Fintype N] [Fintype J]
    [DecidableEq I] [DecidableEq J] [DecidableEq N]

/-- The four updates are full-mode minimizers and their output is exact.
The two intermediate rank tests and final independence are conclusions. -/
def Success (C : Config I J) (S : Start N I) (T : Array3 N) : Prop :=
  let Y₀ := C.initial S
  let Z₀ : Slots N I J := Slots.tags S
  let X₁ := C.first S T
  let Y₂ := C.second S T X₁
  let X₃ := C.third S T Y₂
  let Z₄ : Slots N I J := Slots.finalTags (coefficients T X₃.mark Y₂.mark)
  C.SecondOK S T X₁ ∧ C.ThirdOK S T Y₂ ∧ Function.Injective (products X₃.mark Y₂.mark).mulVec ∧
  (∀ U : Slots N I J, loss T (X₁.cp Y₀ Z₀) ≤ loss T (U.cp Y₀ Z₀)) ∧
  (∀ V : Slots N I J, loss T (X₁.cp Y₂ Z₀) ≤ loss T (X₁.cp V Z₀)) ∧
  (∀ U : Slots N I J, loss T (X₃.cp Y₂ Z₀) ≤ loss T (U.cp Y₂ Z₀)) ∧
  (∀ W : Slots N I J, loss T (X₃.cp Y₂ Z₄) ≤ loss T (X₃.cp Y₂ W)) ∧
  X₃.cp Y₂ Z₄ = T

theorem Model.success [Nonempty J] {C : Config I J} {S : Start N I} {T : Array3 N}
    {A B : Matrix N I ℝ} {F : Input I} (h : Model C S T A B F)
    (ht : Function.Injective C.t) (hm : Fintype.card J = 2 * (Fintype.card I - 1) + 1)
    {Z : Matrix N I ℝ} (he : T = target A B Z) : Success C S T := by
  obtain ⟨h₁, h₂, h₃⟩ := h.full_minima
  have fit := h.last_fit ht hm he
  refine ⟨h.secondOK, h.thirdOK, ?_, h₁, h₂, h₃, ?_, fit⟩
  · rw [funext h.mark₃, funext h.mark₂]
    exact h.independent ht hm
  intro W
  rw [fit]
  exact exact_min T _

theorem success_for_start [Nonempty J] (C : Config I J) (S : Start N I)
    (hp : ∀ j, 0 < C.t j) (ht : Function.Injective C.t)
    (hm : Fintype.card J = 2 * (Fintype.card I - 1) + 1)
    (base : Draw N I) {v : NNReal} (hv : v ≠ 0) :
    ∀ᵐ w ∂smoothed base v, Success C S (Start.tensor w) := by
  filter_upwards [S.regular C hp base hv] with w hw
  have model : Model C S (Start.tensor w) (Start.factor w 0) (Start.factor w 1) (S.data w) :=
    ⟨rfl, rfl, rfl, hw.1, hw.2.1, hw.2.2⟩
  exact model.success ht hm (Z := Start.factor w 2) rfl

instance : Finite (Start N I) :=
  Finite.of_injective (fun s : Start N I ↦ (s.idx, s.g, s.h))
    (by rintro ⟨w, g, h, _⟩ ⟨w', g', h', _⟩; simp +contextual)

variable {n r : ℕ}

/-- Exact rational nodes, numbered from 1 through 2r - 1. -/
def standard (hr : 0 < r) : Config (Fin r) (Fin (2 * r - 1)) where
  e := ⟨0, hr⟩
  t j := ((j.val : ℝ) + 1) / (2 * r)

theorem exists_start (hn : max 2 r ≤ n) : Nonempty (Start (Fin n) (Fin r)) := by
  have h₁ : 2 ≤ n := le_trans (le_max_left _ _) hn
  have h₂ : r ≤ n := le_trans (le_max_right _ _) hn
  exact ⟨Fin.castLEEmb h₂, ⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩

/-- For each fixed base triple, almost surely all coordinate starts succeed simultaneously. -/
theorem four_updates (hr : 0 < r) (hn : max 2 r ≤ n) (base : Draw (Fin n) (Fin r))
    {v : NNReal} (hv : v ≠ 0) :
    Nonempty (Start (Fin n) (Fin r)) ∧
    ∀ᵐ w ∂smoothed base v, ∀ S : Start (Fin n) (Fin r),
      Success (standard hr) S (Start.tensor w) := by
  have : Nonempty (Fin (2 * r - 1)) := ⟨⟨0, by omega⟩⟩
  refine ⟨exists_start hn, ae_all_iff.mpr fun S ↦ success_for_start _ S ?_ ?_ ?_ base hv⟩
  · intro j
    simp only [standard]
    positivity
  · intro i j he
    simp only [standard] at he
    have hden : (2 * r : ℝ) ≠ 0 := by positivity
    have eq := add_right_cancel ((div_left_inj' hden).mp he)
    exact Fin.ext (by exact_mod_cast eq)
  simp only [Fintype.card_fin]
  omega

end TensorFit.Four
