import TensorFit.Loop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A simultaneous test point for the intermediate solves

The g slice is positive diagonal and the h slice is negative diagonal.
All scalar calculations below concern this specialization alone.
-/

noncomputable section
namespace TensorFit

open Matrix

variable {I K : Type*} [Field K] [Fintype I] [DecidableEq I]

/-- The numerator in the g group during a marked solve. -/
def remainder (G : Matrix I I K) (r : K) (x v : I → K) : Matrix I I K :=
  r • G - vecMulVec x v

/-- Nonvanishing of the additional groups used to realize the two frames. -/
structure State.Safe (S : State I K) (e : I) (t c b a : K) (v : I → K) : Prop
    extends S.Valid e t c b a v where
  base : IsUnit S.G.det
  gx : IsUnit (remainder S.G (2 * b * (1 - t) + a) (S.left e t c a v) v).det
  gy : IsUnit (remainder S.Gᵀ (2 * b * (1 - t) + a)
    (S.right e t c b a v) (S.left e t c a v)).det

namespace Witness

def Regular (u : I → K) : Prop := ∀ i, u i ≠ 0

lemma Regular.det {u : I → K} (h : Regular u) : IsUnit (diagonal u).det := by
  rw [isUnit_iff_ne_zero, det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ ↦ h i)

omit [Fintype I] in
lemma Regular.upd {u : I → K} {z : K} (h : Regular u) (e : I) (hz : z ≠ 0) :
    Regular (Function.update u e z) := by
  intro i
  by_cases hi : i = e
  · rwa [hi, Function.update_self]
  rw [Function.update_of_ne hi]
  exact h i

lemma diagInv {u : I → K} (h : Regular u) :
    (diagonal u)⁻¹ = diagonal (fun i ↦ (u i)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [diagonal_mul_diagonal]
  simpa only [mul_inv_cancel₀ (h _)] using (diagonal_one (n := I) (α := K))

lemma diagFrame {u : I → K} (hu : Regular u) (w : I → K) (s : K) :
    frame (diagonal w) s (diagonal u) = diagonal (fun i ↦ s * w i / u i) := by
  rw [frame, diagonal_transpose, diagInv hu, diagonal_mul_diagonal, ← diagonal_smul]
  congr 1
  ext i
  simp [div_eq_mul_inv, mul_assoc]

omit [Fintype I] [DecidableEq I] in
lemma regularFrame {u w : I → K} {s : K} (hu : Regular u) (hw : Regular w) (hs : s ≠ 0) :
    Regular (fun i ↦ s * w i / u i) :=
  fun i ↦ div_ne_zero (mul_ne_zero hs (hw i)) (hu i)

omit [Fintype I] in
lemma outer_single (e : I) (x y : K) :
    vecMulVec (Pi.single e x) (Pi.single e y) = diagonal (Pi.single e (x * y)) := by
  ext i j
  simp only [vecMulVec_apply, diagonal_apply, Pi.single_apply]
  split_ifs with h k l <;> simp_all

omit [Fintype I] in
lemma diagDrop (u : I → K) (e : I) (x y t : K) :
    dropTerm (diagonal u) t (Pi.single e x) (Pi.single e y) =
      diagonal (Function.update u e (u e - t * (x * y))) := by
  rw [dropTerm, outer_single, ← diagonal_smul, diagonal_sub]
  congr 1
  ext i
  by_cases hi : i = e
  · simp [hi]
  simp [hi]

lemma diagExtra {u d : I → K} {c z : K} (hu : Regular u) (hd : Regular d)
    (hc : c ≠ 0) (hz : z ≠ 0) (h : I → K) (e : I) (a : K) :
    extra (diagonal h) (diagonal d) (diagonal u) e c a (Pi.single e z) =
      diagonal (fun i ↦ a * h i / Function.update (fun j ↦ c * d j / u j) e z i) := by
  rw [extra, diagonal_transpose, diagFrame hu, swapped, diagonal_updateCol_single]
  exact diagFrame ((regularFrame hu hd hc).upd e hz) h a

lemma diagKeep {u d : I → K} {c z : K} (hu : Regular u) (hd : Regular d)
    (hc : c ≠ 0) (hz : z ≠ 0) (h : I → K) (e : I) (t a : K) :
    keep (diagonal h) (diagonal d) (diagonal u) e t c a (Pi.single e z) =
      Pi.single e (a * h e / (t * z)) := by
  rw [keep, diagExtra hu hd hc hz, col_diagonal, Function.update_self]
  ext i
  by_cases hi : i = e
  · simp only [hi, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same]
    simp [div_eq_mul_inv, mul_comm, mul_assoc]
  simp [hi]

lemma diagMix {u d : I → K} {c z : K} (hu : Regular u) (hd : Regular d)
    (hc : c ≠ 0) (hz : z ≠ 0) (h : I → K) (e : I) (b a : K) :
    mix (diagonal h) (diagonal d) (diagonal u) e c b a (Pi.single e z) =
      diagonal fun i ↦ (b * d i + if i = e then 0 else a * h i) / (c * d i / u i) := by
  rw [mix, diagExtra hu hd hc hz, diagonal_transpose, diagFrame hu,
    diagFrame (regularFrame hu hd hc), omitColumn]
  have hzero : (0 : I → K) = Pi.single e 0 := by ext; simp
  rw [hzero, diagonal_updateCol_single, diagonal_add]
  congr 1
  ext i
  by_cases hi : i = e
  · simp [hi]
  simp [hi, add_div]

end Witness
end TensorFit
