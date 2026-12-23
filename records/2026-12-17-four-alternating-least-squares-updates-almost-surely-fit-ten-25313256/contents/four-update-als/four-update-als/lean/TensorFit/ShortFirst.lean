import TensorFit.Cardinal
import TensorFit.FourFinal

/-!
# Selecting a first-mode minimizer by a simultaneous linear system

The first two equations specify the column pair that can be fitted.
The additional equations ask that consecutive moments of the first
matrix belong to the paired residual column space. At the square endpoint
the fitted column is also available. Only tensor data and the starting
coordinates occur in the definition. We prove existence and uniqueness
of the first matrix on the successful event.
-/

noncomputable section
namespace TensorFit.Three
open Matrix Four

variable {N : Type*} [Fintype N] {m r : ℕ} {t : Fin m → ℝ}
    {g h a : N} {T : Array3 N} {A B : Matrix N (Fin r) ℝ} {d : Fin r → ℝ}

/-- Column obtained by taking a power-weighted sum of the slots. -/
def moment (t : Fin m → ℝ) (X : Matrix N (Fin m) ℝ) (j : ℕ) : N → ℝ :=
  X *ᵥ fun i ↦ t i ^ j

/-- After fitting the two columns, the residual is the original tensor
with just those two columns deleted. If the ambient dimension equals the
rank, the same column pair is allowed in the span as well. -/
def First (r : ℕ) (t : Fin m → ℝ) (g h a : N) (T : Array3 N)
    (X : Matrix N (Fin m) ℝ) : Prop :=
  moment t X 0 = (T g).col a ∧ moment t X 1 = (T h).col a ∧
  ∀ j : ℕ, j + 1 < m → ∃ z : N → ℝ, (r < Fintype.card N → z a = 0) ∧
    T g *ᵥ z = moment t X j ∧ T h *ᵥ z = moment t X (j+1)

/-- The unique solution in the first factor, when the linear tests hold.
The zero value off the existence event is unused. -/
def first (r : ℕ) (t : Fin m → ℝ) (g h a : N) (T : Array3 N) :
    Matrix N (Fin m) ℝ := by
  classical
  exact if q : ∃ X, First r t g h a T X then q.choose else 0

/-- Generic conditions used only in the proof. The basis A absorbs the
nonzero third-factor coefficients of the g slice. -/
structure Model (t : Fin m → ℝ) (g h a : N) (T : Array3 N)
    (A B : Matrix N (Fin r) ℝ) (d : Fin r → ℝ) : Prop where
  hr : 2 ≤ r
  hm : m = 2 * (r - 1) + 1
  distinct : g ≠ h
  ht : Function.Injective t
  hd : Function.Injective d
  hs : ∀ j i, t j ≠ d i
  hp : ∀ i, B a i ≠ 0
  hA : Function.Injective A.mulVec
  hB : ∀ z : Fin r → ℝ, ∃ u : N → ℝ, (r < Fintype.card N → u a = 0) ∧ Bᵀ *ᵥ u = z
  hfull : Function.Injective B.mulVec
  tg : T g = A * Bᵀ
  th : T h = A * diagonal d * Bᵀ
  tensor : ∃ Z : Matrix N (Fin r) ℝ, T = target A B Z

omit [Fintype N] in
lemma moments_injective (ht : Function.Injective t) {U V : Matrix N (Fin m) ℝ}
    (h : ∀ l : ℕ, l < m → moment t U l = moment t V l) : U = V := by
  have he : U * vandermonde t = V * vandermonde t := by
    ext i j
    exact congrFun (h j.val j.isLt) i
  have he' := congrArg (fun x ↦ x * (vandermonde t)⁻¹) he
  simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (unit_vander ht), Matrix.mul_one] using he'

namespace Model

variable (q : Model t g h a T A B d)
include q

lemma size : r < m := by
  have := q.hm
  have := q.hr
  omega

lemma moments {l : ℕ} (hl : l < m) :
    moment t (A * left d (B a) t) l = A *ᵥ (fun i ↦ B a i * d i ^ l) := by
  rw [moment, ← mulVec_mulVec, left_power _ q.ht hl]

lemma compatible : First r t g h a T (A * left d (B a) t) := by
  have hm := q.size
  have hr := q.hr
  refine ⟨?_, ?_, ?_⟩
  · rw [q.moments (by omega), q.tg]
    simp only [pow_zero, mul_one]
    rfl
  · rw [q.moments (by omega), q.th]
    change A *ᵥ _ = (A * diagonal d) *ᵥ (B a)
    rw [← mulVec_mulVec]
    congr 1
    funext i
    simp [mulVec_diagonal, mul_comm]
  intro l hl
  obtain ⟨z, hz, hB⟩ := q.hB (fun i ↦ B a i * d i ^ l)
  refine ⟨z, hz, ?_, ?_⟩
  · rw [q.tg, ← mulVec_mulVec, hB, q.moments (by omega)]
  · rw [q.th, ← mulVec_mulVec, hB, q.moments hl, ← mulVec_mulVec]
    congr 1
    funext i
    rw [mulVec_diagonal, pow_succ]
    ring

lemma unique {U V : Matrix N (Fin m) ℝ} (hu : First r t g h a T U)
    (hv : First r t g h a T V) : U = V := by
  apply moments_injective q.ht
  intro l
  induction l with
  | zero => exact fun _ ↦ hu.1.trans hv.1.symm
  | succ l ih =>
    intro hl
    obtain ⟨z, _, hgz, hhz⟩ := hu.2.2 l hl
    obtain ⟨w, _, hgw, hhw⟩ := hv.2.2 l hl
    have he := hgz.trans ((ih (by omega)).trans hgw.symm)
    rw [q.tg, ← mulVec_mulVec, ← mulVec_mulVec] at he
    rw [← hhz, ← hhw, q.th]
    simp only [← mulVec_mulVec, q.hA he]

lemma first_ok : First r t g h a T (first r t g h a T) := by
  classical
  have he : ∃ U, First r t g h a T U := ⟨_, q.compatible⟩
  rw [first, dite_eq_left he]
  exact he.choose_spec

lemma first_eq : first r t g h a T = A * left d (B a) t :=
  q.unique q.first_ok q.compatible

end Model
end TensorFit.Three
