import TensorFit.Circuit
import TensorFit.LeastSquares

/-!
# Arithmetic counts for matrix operations

Parameters of a trace are fixed before evaluating it. Looking up a
known entry costs nothing, even if it is used more than once.
-/

noncomputable section
namespace TensorFit.Arith
open Matrix Fintype

variable {Ω N I J : Type*} {s t : Pool Ω} {c : Wire Ω}

def Stored (s : Pool Ω) (A : Ω → Matrix N I ℝ) : Prop :=
  ∀ i j, Known s fun x ↦ A x i j

def HaveVec (s : Pool Ω) (v : Ω → I → ℝ) : Prop :=
  ∀ i, Known s fun x ↦ v x i

def Make (s : Pool Ω) (n : ℕ) (A : Ω → Matrix N I ℝ) :=
  Within s n fun t ↦ Stored t A

def MakeVec (s : Pool Ω) (n : ℕ) (v : Ω → I → ℝ) :=
  Within s n fun t ↦ HaveVec t v

variable {A B : Ω → Matrix N I ℝ} {v w : Ω → I → ℝ} {m n : ℕ}

theorem Stored.mono (a : Stored s A) (h : s ⊆ t) : Stored t A :=
  fun i j ↦ (a i j).mono h

theorem HaveVec.mono (a : HaveVec s v) (h : s ⊆ t) : HaveVec t v :=
  fun i ↦ (a i).mono h

theorem Make.le (a : Make s m A) (h : m ≤ n) : Make s n A := Within.le a h

theorem Make.after (a : Make s m A) (h : s ⊆ t) : Make t m A :=
  Within.after a h fun _ _ hs b ↦ b.mono hs

theorem stored_zero : Stored s (fun _ ↦ (0 : Matrix N I ℝ)) :=
  fun _ _ ↦ known_zero _

theorem haveVec_zero : HaveVec s (fun _ ↦ (0 : I → ℝ)) := fun _ ↦ known_zero _

theorem haveVec_single [DecidableEq I] (i : I) :
    HaveVec s (fun _ ↦ Pi.single i (1 : ℝ)) := by
  intro j
  by_cases e : j = i
  · subst j
    simpa using known_one s
  simpa [e] using known_zero s

theorem stored_one [DecidableEq I] : Stored s (fun _ ↦ (1 : Matrix I I ℝ)) := by
  intro i j
  by_cases e : i = j
  · simpa [one_apply, e] using known_one s
  simpa [one_apply, e] using known_zero s

theorem Stored.tr (a : Stored s A) : Stored s (fun x ↦ (A x)ᵀ) := fun i j ↦ a j i

theorem Stored.col (a : Stored s A) (i : I) : HaveVec s (fun x ↦ (A x).col i) :=
  fun j ↦ a j i

theorem Stored.row (a : Stored s A) (i : N) : HaveVec s (fun x ↦ A x i) :=
  fun j ↦ a i j

theorem Stored.update [DecidableEq I] {v : Ω → N → ℝ} (a : Stored s A)
    (i : I) (b : HaveVec s v) : Stored s (fun x ↦ (A x).updateCol i (v x)) := by
  intro j k
  by_cases e : k = i
  · simpa [e] using b j
  simpa [e] using a j k

theorem make [Fintype N] [Fintype I] (M : Ω → Matrix N I ℝ)
    (h : ∀ i j, Fetch s n (fun x ↦ M x i j)) : Make s (card N * card I * n) M := by
  obtain ⟨t, a, b⟩ := tabulate (fun ij : N × I ↦ fun x ↦ M x ij.1 ij.2)
    (fun ij ↦ h ij.1 ij.2)
  rw [Fintype.card_prod] at a
  exact ⟨_, a, fun i j ↦ b (i, j)⟩

theorem make₁ [Fintype N] [Fintype I] (M : Ω → Matrix N I ℝ)
    (h : ∀ i j, Fetch s 1 (fun x ↦ M x i j)) : Make s (card N * card I) M := by
  simpa only [mul_one] using make M h

theorem makeVec [Fintype I] (v : Ω → I → ℝ)
    (h : ∀ i, Fetch s n (fun x ↦ v x i)) : MakeVec s (card I * n) v :=
  tabulate (fun i x ↦ v x i) h

theorem HaveVec.sub [Fintype I] (a : HaveVec s v) (b : HaveVec s w) :
    MakeVec s (card I) (fun x ↦ v x - w x) := by
  simpa only [mul_one] using makeVec (fun x ↦ v x - w x) (fun i ↦ (a i).sub (b i))

theorem HaveVec.dot [Fintype I] (a : HaveVec s v) (b : HaveVec s w) :
    Fetch s (card I * 2) (fun x ↦ v x ⬝ᵥ w x) :=
  sum_of (fun i x ↦ v x i * w x i) (fun i ↦ (a i).mul (b i))

theorem HaveVec.outer [Fintype I] [Fintype J] {w : Ω → J → ℝ}
    (a : HaveVec s v) (b : HaveVec s w) :
    Make s (card I * card J) (fun x ↦ vecMulVec (v x) (w x)) :=
  make₁ _ fun i j ↦ (a i).mul (b j)

variable [Fintype N] [Fintype I]

theorem Stored.add (a : Stored s A) (b : Stored s B) :
    Make s (card N * card I) (fun x ↦ A x + B x) :=
  make₁ _ fun i j ↦ (a i j).add (b i j)

theorem Stored.sub (a : Stored s A) (b : Stored s B) :
    Make s (card N * card I) (fun x ↦ A x - B x) :=
  make₁ _ fun i j ↦ (a i j).sub (b i j)

theorem Stored.scale (a : Stored s A) (b : Known s c) :
    Make s (card N * card I) (fun x ↦ c x • A x) :=
  make₁ _ fun i j ↦ b.mul (a i j)

theorem Stored.mulVec (a : Stored s A) (b : HaveVec s v) :
    MakeVec s (card N * (card I * 2)) (fun x ↦ A x *ᵥ v x) :=
  makeVec _ fun i ↦ (a.row i).dot b

theorem Stored.mul [Fintype J] {B : Ω → Matrix I J ℝ} (a : Stored s A) (b : Stored s B) :
    Make s (card N * card J * (card I * 2)) (fun x ↦ A x * B x) :=
  make _ fun i j ↦ (a.row i).dot (b.col j)

theorem Stored.mul_diag [DecidableEq I] (a : Stored s A) (b : HaveVec s v) :
    Make s (card N * card I) (fun x ↦ A x * diagonal (v x)) := by
  apply make₁
  intro i j
  simp only [Matrix.mul_diagonal]
  exact (a i j).mul (b j)

theorem make_sum [Fintype J] (A : J → Ω → Matrix N I ℝ) (h : ∀ j, Make s n (A j)) :
    Make s (card J * n + card N * card I * card J) (fun x ↦ ∑ j, A j x) := by
  obtain ⟨t, a, b⟩ := batch (P := fun j t ↦ Stored t (A j)) h
    (fun _ _ _ hs b ↦ b.mono hs)
  have ht := make (s := t) (n := card J) (fun x ↦ ∑ j, A j x) (by
    intro i k
    simp only [Matrix.sum_apply]
    exact Arith.sum (fun j x ↦ A j x i k) fun j ↦ b j i k)
  obtain ⟨u, c, d⟩ := ht
  exact ⟨_, a.join c, d⟩

end TensorFit.Arith
