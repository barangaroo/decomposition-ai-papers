import TensorFit.SafeLines
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# The balanced initial tie rule

The variables u and v are the coefficients of the two selected tensor
slices in component coordinates. The matrix U gives the projection
coordinates of the second factors on their starting frame.
-/

noncomputable section
namespace TensorFit
open Matrix MeasureTheory

/-- The three arrays entering the latent recurrence. -/
structure Input (I : Type*) where
  u : I → ℝ
  v : I → ℝ
  U : Matrix I I ℝ

variable {I E : Type*} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- Sufficient variation in the input arrays. -/
structure Varies (f : E → Input I) : Prop where
  u : ∀ z, VLines z (fun w ↦ (f w).u)
  v : ∀ z, VLines z (fun w ↦ (f w).v)
  U : ∀ z, MLines z (fun w ↦ (f w).U)
  onto : Function.Surjective f

namespace Input

variable (F : Input I)

def d (i : I) := F.v i / F.u i

def tilt (i : I) := F.v i - (1 / 2) * F.u i

/-- The common state after two balanced solves and the first ordinary solve. -/
def start : State I ℝ where
  G := diagonal F.u
  H := diagonal F.v
  P := (1 / 2 : ℝ) • (diagonal F.tilt * F.U)
  Q := F.Uᵀ⁻¹

/-- Every unused mark has the same second vector. -/
def plan (e : I) (t : ℕ → ℝ) : Plan I ℝ :=
  ⟨e, 1 / 2, 3 / 8, 1 / 4, t, fun _ ↦ F.start.Q.col e⟩

/-- The complete list of latent nondegeneracy conditions. -/
structure Regular (e : I) (t : ℕ → ℝ) (m : ℕ) : Prop where
  hu : ∀ i, F.u i ≠ 0
  hv : ∀ i, F.v i ≠ 0
  hs : ∀ i, F.tilt i ≠ 0
  hU : IsUnit F.U.det
  hd : Function.Injective F.d
  hsep : ∀ j : Fin m, ∀ i, t j ≠ F.d i
  hp : ∀ i, F.start.P i e ≠ 0
  hq : ∀ i, F.start.Q i e ≠ 0
  safe : ∀ j < m, ((F.plan e t).run F.start j).Safe e (t j) (1 / 2) (3 / 8) (1 / 4)
    (F.start.Q.col e)

variable {F} {e : I} {m : ℕ} {t : ℕ → ℝ}

lemma Regular.good (h : F.Regular e t m) : (F.plan e t).Good F.start m :=
  ⟨by norm_num [plan], by norm_num [plan], fun j hj ↦ (h.safe j hj).toValid⟩

theorem Regular.fit (h : F.Regular e t m)
    (ht : Function.Injective (fun j : Fin m ↦ t j))
    (hm : 2 * (Fintype.card I - 1) < m) (w : I → ℝ) :
    ∃ z : Fin m → ℝ, ∀ i k, ∑ j : Fin m, z j *
      ((F.plan e t).x F.start j i * (F.plan e t).y F.start j k) =
      if i = k then w i else 0 :=
  h.good.fit h.hd (fun i ↦ div_ne_zero (h.hv i) (h.hu i)) ht h.hsep hm h.hp h.hq
    (u := F.u) (v := F.v) rfl rfl (fun i ↦ (div_mul_cancel₀ _ (h.hu i)).symm) w

/-- The particular specialization for intermediate supports. -/
def test (I : Type*) [DecidableEq I] : Input I := ⟨fun _ ↦ 1, fun _ ↦ -1, 1⟩

lemma testQ : (test I).start.Q = 1 := by simp [start, test]

lemma testStart : Witness.Test (test I).start := by
  refine ⟨⟨fun _ ↦ 1, fun _ ↦ by norm_num, rfl⟩,
    ⟨fun _ ↦ -1, fun _ ↦ by norm_num, rfl⟩, ?_, ?_⟩
  · refine ⟨fun _ ↦ (1 / 2 : ℝ) * (-1 - (1 / 2) * 1), fun _ ↦ by norm_num, ?_⟩
    simp only [start, test, Matrix.mul_one, ← diagonal_smul]
    rfl
  exact ⟨_, fun _ ↦ one_ne_zero, testQ.trans diagonal_one.symm⟩

lemma testSafe (e : I) (ht : ∀ i < m, 0 < t i ∧ t i < 1) :
    ∀ i < m, (((test I).plan e t).run (test I).start i).Safe e (t i) (1 / 2)
      (3 / 8) (1 / 4) ((test I).start.Q.col e) := by
  apply Witness.throughout (P := (test I).plan e t) testStart <;> try norm_num [plan]
  · exact ht
  intro i _
  refine ⟨1, one_ne_zero, ?_⟩
  rw [testQ, ← diagonal_one, col_diagonal]

end Input

namespace Varies

variable {f : E → Input I} (h : Varies f)
include h

omit [Fintype I] [DecidableEq I] in
lemma tilt (z : E) : VLines z (fun w ↦ (f w).tilt) :=
  fun i ↦ (h.v z i).sub ((OnLines.const (1 / 2)).mul (h.u z i))

lemma start {z : E} (hU : IsUnit (f z).U.det) : SLines z (fun w ↦ (f w).start) := by
  exact ⟨(h.u z).diag, (h.v z).diag, ((h.tilt z).diag.mul (h.U z)).smul (1 / 2),
    (h.U z).tr.inv (by rwa [det_transpose])⟩

omit [Fintype I] [DecidableEq I] in
lemma d {z : E} (i : I) (hu : (f z).u i ≠ 0) : OnLines z (fun w ↦ (f w).d i) := by
  simp only [Input.d, div_eq_mul_inv]
  exact (h.v z i).mul ((h.u z i).inv hu)

end Varies
end TensorFit
