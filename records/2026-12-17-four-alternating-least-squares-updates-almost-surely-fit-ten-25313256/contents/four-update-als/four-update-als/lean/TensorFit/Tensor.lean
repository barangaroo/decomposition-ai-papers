import TensorFit.Generic

/-!
# From diagonal interpolation to the original tensor

Represent the third-order array by its matrix slices, in the original
coordinates. No orthogonality of the true factor matrices is needed.
-/

noncomputable section
namespace TensorFit
open Matrix

variable {I J N Z K : Type*} [Field K] [Fintype I] [DecidableEq I] [Fintype J]

/-- Every latent diagonal has a representation in the stored pairs. -/
def Spans (x y : J → I → K) : Prop :=
  ∀ w : I → K, ∃ z : J → K, ∀ i k, ∑ j, z j * (x j i * y j k) =
    if i = k then w i else 0

/-- Slices of a tensor formed from three factor matrices. -/
def target (A B : Matrix N I K) (C : Matrix Z I K) (k : Z) : Matrix N N K :=
  A * diagonal (C k) * Bᵀ

lemma target_entry (A B : Matrix N I K) (C : Matrix Z I K) (a b : N) (k : Z) :
    target A B C k a b = ∑ i, A a i * B b i * C k i := by
  simp only [target, mul_apply, transpose_apply, diagonal_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_ite, mul_comm, mul_left_comm]

/-- A fitted tensor using a list of paired physical vectors and coefficients per slice. -/
def paired (x y : J → N → K) (z : Z → J → K) (k : Z) : Matrix N N K :=
  ∑ j, z k j • vecMulVec (x j) (y j)

lemma paired_entry (x y : J → N → K) (z : Z → J → K) (a b : N) (k : Z) :
    paired x y z k a b = ∑ j, x j a * y j b * z k j := by
  simp only [paired, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

omit [Fintype I] in
lemma Spans.diagonal {x y : J → I → K} (h : Spans x y) (w : I → K) :
    ∃ z : J → K, ∑ j, z j • vecMulVec (x j) (y j) = Matrix.diagonal w := by
  obtain ⟨z, hz⟩ := h w
  refine ⟨z, ?_⟩
  ext i k
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply,
    diagonal_apply, hz]

theorem Spans.fit {x y : J → I → K} (h : Spans x y) (A B : Matrix N I K) (C : Matrix Z I K) :
    ∃ z : Z → J → K, paired (fun j ↦ A *ᵥ x j) (fun j ↦ B *ᵥ y j) z = target A B C := by
  choose z hz using fun k ↦ h.diagonal (C k)
  refine ⟨z, funext fun k ↦ ?_⟩
  simp only [target, ← hz k, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul, mul_vecMulVec, vecMulVec_mul, vecMul_transpose, paired]

theorem Input.Regular.fitTensor {F : Input I} {m : ℕ} {t : ℕ → ℝ} {e : I}
    (h : F.Regular e t m) (ht : Function.Injective (fun j : Fin m ↦ t j))
    (hm : 2 * (Fintype.card I - 1) < m) (A B : Matrix N I ℝ) (C : Matrix Z I ℝ) :
    ∃ z : Z → Fin m → ℝ, paired (fun j : Fin m ↦ A *ᵥ (F.plan e t).x F.start j)
      (fun j : Fin m ↦ B *ᵥ (F.plan e t).y F.start j) z = target A B C :=
  Spans.fit (J := Fin m) (h.fit ht hm) A B C

end TensorFit
