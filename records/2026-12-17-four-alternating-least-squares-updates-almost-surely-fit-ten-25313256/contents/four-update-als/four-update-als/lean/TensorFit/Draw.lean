import TensorFit.FourGeneric
import TensorFit.Gaussian

/-!
# From arbitrary smoothed entries to the component equations
-/

noncomputable section
namespace TensorFit
open Matrix MeasureTheory

/-- The three factor matrices, written as a single list of real entries. -/
abbrev Draw (N I : Type*) := Fin 3 × N × I → ℝ

variable {I N J : Type*} [Fintype I] [DecidableEq I] [Fintype N] [DecidableEq N]

/-- The second-mode selection and the ordered pair of third-mode coordinates. -/
structure Start (N I : Type*) where
  idx : I ↪ N
  g : N
  h : N
  distinct : g ≠ h

namespace Start

variable (S : Start N I)

/-- Coordinate columns used for the second-mode initialization. -/
def W : Matrix N I ℝ := of fun i j ↦ if i = S.idx j then 1 else 0

omit [Fintype I] [DecidableEq I] in
lemma select (A : Matrix J N ℝ) (a : J) (i : I) : (A * S.W) a i = A a (S.idx i) := by
  simp [mul_apply, W, mul_ite]

omit [Fintype I] [DecidableEq I] in
lemma selected (A : Matrix N I ℝ) (i j : I) : (Aᵀ * S.W) i j = A (S.idx j) i :=
  S.select Aᵀ i j

omit [Fintype I] in
lemma gram : S.Wᵀ * S.W = 1 := by
  ext i j
  rw [selected, one_apply]
  simp [W, eq_comm]

lemma full {A : Matrix N I ℝ} (h : IsUnit (Aᵀ * S.W).det) : Function.Injective A.mulVec := by
  have h' : IsUnit (S.Wᵀ * A).det := by simpa [transpose_mul] using
    (show IsUnit ((Aᵀ * S.W)ᵀ).det by rwa [det_transpose])
  intro x y eq
  apply mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr h')
  rw [← mulVec_mulVec, ← mulVec_mulVec, eq]

/-- Extract a mode from an entry array. -/
def factor (w : Draw N I) (mode : Fin 3) : Matrix N I ℝ :=
  of fun a i ↦ w (mode, a, i)

def data (w : Draw N I) : Input I :=
  ⟨(factor w 2) S.g, (factor w 2) S.h, (factor w 1)ᵀ * S.W⟩

def tensor (w : Draw N I) := target (factor w 0) (factor w 1) (factor w 2)

omit [DecidableEq I] in
lemma lines (z : Draw N I) (d : Fin 3) :
    MLines z (fun w ↦ (factor w d)ᵀ * S.W) := by
  intro i j
  simp only [selected]
  exact OnLines.coord z (d, S.idx j, i)

omit [DecidableEq I] in
lemma varies : Varies S.data := by
  refine ⟨fun z i ↦ OnLines.coord z (2, S.g, i), fun z i ↦ OnLines.coord z (2, S.h, i),
    fun z ↦ S.lines z 1, ?_⟩
  intro F
  let w : Draw N I := fun (d, a, i) ↦ if d = 2 then
    (if a = S.g then F.u i else F.v i) else Function.extend S.idx (F.U i) 0 a
  refine ⟨w, ?_⟩
  have u : (factor w 2) S.g = F.u := by ext i; simp [w, factor]
  have v : (factor w 2) S.h = F.v := by ext i; simp [w, factor, S.distinct.symm]
  have U : (factor w 1)ᵀ * S.W = F.U := by
    ext i j
    rw [selected]
    simp [w, factor, S.idx.injective.extend_apply]
  rw [data, u, v, U]

include S in
lemma ae_full (d : Fin 3) : ∀ᵐ w : Draw N I, Function.Injective (factor w d).mulVec := by
  let z : Draw N I := fun (_, a, i) ↦ S.W a i
  have hz : (factor z d)ᵀ * S.W = 1 := S.gram
  have hu := (S.lines z d).ae_unit (by simp [hz]) volume
  filter_upwards [hu] with w hw
  exact S.full hw

theorem regular [Fintype J] (C : Four.Config I J) (ht : ∀ j, 0 < C.t j)
    (base : Draw N I) {v : NNReal} (hv : v ≠ 0) :
    ∀ᵐ w ∂smoothed base v, Function.Injective (factor w 0).mulVec ∧
      Function.Injective (factor w 1).mulVec ∧ C.Regular (S.data w) :=
  (smoothed_ac base hv).ae_le ((S.ae_full 0).and
    ((S.ae_full 1).and (C.ae_regular S.varies volume ht)))

end Start
end TensorFit
