import TensorFit.Theorem
import TensorFit.LowerSmoothed

/-!
# Closure of the explicit updates under field operations
-/

noncomputable section
namespace TensorFit
open Matrix

/-- Every entry is in the specified real subfield. -/
def Over {N I : Type*} (K : Subfield ℝ) (M : Matrix N I ℝ) := ∀ i j, M i j ∈ K

namespace Over

variable {N I J : Type*} {K : Subfield ℝ} {A B : Matrix N I ℝ}

lemma nat (K : Subfield ℝ) (n : ℕ) : (n : ℝ) ∈ K := by
  simp

lemma zero (K : Subfield ℝ) : Over K (0 : Matrix N I ℝ) := fun _ _ ↦ K.zero_mem

lemma tr (h : Over K A) : Over K Aᵀ := fun i j ↦ h j i

lemma add (h : Over K A) (k : Over K B) : Over K (A + B) :=
  fun i j ↦ K.add_mem (h i j) (k i j)

lemma sub (h : Over K A) (k : Over K B) : Over K (A - B) :=
  fun i j ↦ K.sub_mem (h i j) (k i j)

lemma smul {b : ℝ} (h : Over K A) (hb : b ∈ K) : Over K (b • A) :=
  fun i j ↦ K.mul_mem hb (h i j)

lemma update [DecidableEq I] {v : N → ℝ} (h : Over K A) (e : I) (hv : ∀ i, v i ∈ K) :
    Over K (A.updateCol e v) := by
  intro i j
  simp only [updateCol_apply]
  split
  · exact hv i
  exact h i j

lemma diag [DecidableEq I] {u : I → ℝ} (hu : ∀ i, u i ∈ K) : Over K (diagonal u) := by
  intro i j
  rw [diagonal_apply]
  split
  · exact hu i
  exact K.zero_mem

lemma sum [Fintype J] {F : J → Matrix N I ℝ} (h : ∀ j, Over K (F j)) : Over K (∑ j, F j) := by
  intro i k
  rw [Matrix.sum_apply]
  exact K.sum_mem fun j _ ↦ h j i k

variable [Fintype I]

lemma mul {D : Matrix I J ℝ} (h : Over K A) (k : Over K D) : Over K (A * D) := by
  intro i j
  rw [mul_apply]
  exact K.sum_mem fun l _ ↦ K.mul_mem (h _ l) (k l _)

variable [DecidableEq I] {D : Matrix I I ℝ}

lemma det (h : Over K D) : D.det ∈ K := by
  rw [det_apply']
  exact K.sum_mem fun σ _ ↦ K.mul_mem (K.intCast_mem _) (K.prod_mem fun i _ ↦ h _ i)

lemma adj (h : Over K D) : Over K D.adjugate := by
  intro i j
  rw [adjugate_apply]
  apply det
  intro a b
  rw [updateRow_apply]
  split
  · rw [Pi.single_apply]
    split
    · exact K.one_mem
    exact K.zero_mem
  exact h _ _

lemma inv (h : Over K D) : Over K D⁻¹ := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv]
  exact h.adj.smul (K.inv_mem h.det)

lemma solve [Fintype N] {T : Matrix J N ℝ} (ht : Over K T) (hy : Over K A) :
    Over K (TensorFit.solve T A) :=
  (ht.mul hy).mul (hy.tr.mul hy).inv

omit [Fintype I] in
lemma weighted [Fintype J] {F : J → Matrix N I ℝ} {b : J → ℝ}
    (h : ∀ j, Over K (F j)) (hb : ∀ j, b j ∈ K) (e : I) :
    Over K (∑ j, b j • (F j).updateCol e 0) :=
  sum fun j ↦ ((h j).update e (fun _ ↦ K.zero_mem)).smul (hb j)

end Over
end TensorFit
