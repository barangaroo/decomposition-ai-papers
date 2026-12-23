import TensorFit.Interpolation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# A residual pencil under removal of a fitted column

The proof uses latent coordinates. Each marked solve has a certificate in
terms of its two target slices. Old columns change those targets, but their
effect on a subsequent direction is only a common scalar.
-/

namespace TensorFit

open Matrix

variable {I K : Type*} [Field K]

/-- The displacement of the residual pair has a fixed one-dimensional image. -/
def Stable (d a : I → K) (G H : Matrix I I K) : Prop :=
  ∃ b : I → K, ∀ i j, H i j - d i * G i j = a i * b j

/-- Delete the contribution of one column to a slice. -/
def dropTerm (G : Matrix I I K) (t : K) (x y : I → K) : Matrix I I K :=
  G - t • vecMulVec x y

@[simp] lemma dropTerm_apply (G : Matrix I I K) (t : K) (x y : I → K) (i j : I) :
    dropTerm G t x y i j = G i j - t * (x i * y j) := rfl

@[simp] lemma dropTerm_transpose (G : Matrix I I K) (t : K) (x y : I → K) :
    (dropTerm G t x y)ᵀ = dropTerm Gᵀ t y x := by
  ext i j
  simp [mul_comm]

/-- The matrix evaluated at the current parameter is unchanged by its removal. -/
lemma dropTerm_invariant (G H : Matrix I I K) (t : K) (x y : I → K) :
    dropTerm H t x y - t • dropTerm G 1 x y = H - t • G := by
  ext i j
  simp
  ring

lemma Stable.diag [DecidableEq I] {d u v : I → K}
    (hv : ∀ i, v i = d i * u i) (a : I → K) :
    Stable d a (diagonal u) (diagonal v) := by
  refine ⟨0, fun i j ↦ ?_⟩
  by_cases h : i = j
  · subst j
    simp [hv]
  simp [diagonal_apply_ne _ h]

lemma Stable.remove {d a x : I → K} {t : K} {G H : Matrix I I K}
    (h : Stable d a G H) (hx : Direction d a t x) (y : I → K) :
    Stable d a (dropTerm G 1 x y) (dropTerm H t x y) := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨c, _, hc⟩ := hx
  refine ⟨fun j ↦ b j - c * y j, fun i j ↦ ?_⟩
  simp only [dropTerm_apply, one_mul]
  linear_combination hb i j - y j * hc i

variable [Fintype I]

/-- A certificate for a marked solve, with all absolute scales allowed to vary. -/
def Extract (G H : Matrix I I K) (p : I → K) (t : K) (x : I → K) : Prop :=
  x ≠ 0 ∧ ∃ (u : I → K) (b c : K), (H - t • G) *ᵥ u = b • p ∧ x = c • H *ᵥ u

lemma Stable.apply {d a : I → K} {G H : Matrix I I K}
    (h : Stable d a G H) (u : I → K) :
    ∃ s : K, ∀ i, (H *ᵥ u) i - d i * (G *ᵥ u) i = a i * s := by
  obtain ⟨b, hb⟩ := h
  refine ⟨b ⬝ᵥ u, fun i ↦ ?_⟩
  simp only [mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by linear_combination u j * hb i j

/-- The output direction depends on the initial pencil through its poles and seed. -/
theorem Stable.direction {d p x : I → K} {t : K} {G H : Matrix I I K}
    (h : Stable d (d * p) G H) (hsep : ∀ i, t ≠ d i) (e : Extract G H p t x) :
    Direction d (d * p) t x := by
  obtain ⟨hn, u, b, c, hu, hx⟩ := e
  obtain ⟨s, hs⟩ := h.apply u
  rw [sub_mulVec, smul_mulVec] at hu
  have hcoord (i : I) : (t - d i) * x i = c * (t * s - b) * (d * p) i := by
    have h1 := congrFun hu i
    have h2 := hs i
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
    rw [hx]
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination c * t * h2 - c * d i * h1
  refine ⟨_, ?_, hcoord⟩
  intro hz
  apply hn
  ext i
  exact (mul_eq_zero.mp ((hcoord i).trans (by rw [hz, zero_mul]))).resolve_left
    (sub_ne_zero.mpr (hsep i))

end TensorFit
