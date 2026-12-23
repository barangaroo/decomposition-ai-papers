import TensorFit.ArithSlots

/-!
# Cost of all the mixed least-squares solves in one update

Each of the marked designs is solved once. The three different
collections of coefficients then use the same stored solutions.
-/

noncomputable section
namespace TensorFit.Arith
open Matrix Fintype Four

namespace Cost

def mixedSolve (n i : ℕ) := n * i + n * i + n * i + solve n n i

def part (n i j : ℕ) := j * (n * i) + n * i * j

def mix (n i j : ℕ) :=
  j * mixedSolve n i + part n i j + part n i j + n * j

def solveScale (n i : ℕ) := solve n n i + n * i

end Cost

variable {Ω N I J : Type*} [Fintype N] [Fintype I] [DecidableEq I]
    {s t : Pool Ω} {T : Ω → Matrix N N ℝ} {U V : Ω → Matrix N I ℝ}
    {v : Ω → J → N → ℝ} {b : ℝ} {C : Config I J}

theorem Stored.solveScale [Project.Sweep I] (a : Stored s T) (d : Stored s U) (hb : Rational b) :
    Make s (Cost.solveScale (card N) (card I)) (fun x ↦ b • TensorFit.solve (T x) (U x)) := by
  obtain ⟨_, u, h⟩ := a.solve d
  obtain ⟨_, w, h'⟩ := h.scale (hb.known _)
  exact ⟨_, u.join w, h'⟩

theorem Stored.mixedSolve [Project.Sweep I] (a : Stored s T) (u : Stored s U) (w : Stored s V)
    (m : ∀ j, HaveVec s fun x ↦ v x j) (ht : Nodes C) (j : J) :
    Make s (Cost.mixedSolve (card N) (card I))
      (fun x ↦ TensorFit.solve (T x) (C.design (U x) (V x) (v x) j)) := by
  obtain ⟨_, t₁, h₁⟩ := u.scale ((ht j).sub_one.known s)
  obtain ⟨_, t₂, h₂⟩ := (w.mono t₁.sub).scale ((ht j).known _)
  obtain ⟨_, t₃, h₃⟩ := (h₁.mono t₂.sub).add h₂
  have r := (t₁.join t₂).join t₃
  obtain ⟨_, t₄, h₄⟩ := (a.mono r.sub).solve (h₃.update C.e ((m j).mono r.sub))
  exact ⟨_, r.join t₄, h₄⟩

variable [Fintype J] {F : Ω → J → Matrix N I ℝ}

theorem make_part (e : I) (h : ∀ j, Stored s (fun x ↦ F x j))
    (c : J → ℝ) (hc : ∀ j, Rational (c j)) :
    Make s (Cost.part (card N) (card I) (card J))
      (fun x ↦ ∑ j, c j • (F x j).updateCol e 0) :=
  make_sum (fun j x ↦ c j • (F x j).updateCol e 0)
    fun j ↦ ((h j).update e haveVec_zero).scale ((hc j).known s)

def Mixed (s : Pool Ω) (C : Config I J) (b : ℝ) (F : Ω → J → Matrix N I ℝ) :=
  Stored s (fun x ↦ C.part₁ (F x) b) ∧ Stored s (fun x ↦ C.part₂ (F x) b) ∧
  ∀ j, HaveVec s (fun x ↦ C.partM (F x) b j)

omit [Fintype N] [Fintype I] in
theorem Mixed.mono (h : Mixed s C b F) (hs : s ⊆ t) : Mixed t C b F :=
  ⟨h.1.mono hs, h.2.1.mono hs, fun j ↦ (h.2.2 j).mono hs⟩

theorem mix (ht : Nodes C) (hb : Rational b)
    (h : ∀ j, Make s (Cost.mixedSolve (card N) (card I)) (fun x ↦ F x j)) :
    Within s (Cost.mix (card N) (card I) (card J)) (fun t ↦ Mixed t C b F) := by
  obtain ⟨_, t₁, h₁⟩ := batch (P := fun j t ↦ Stored t fun x ↦ F x j) h
    (fun _ _ _ he hu ↦ hu.mono he)
  obtain ⟨_, t₂, h₂⟩ := make_part C.e h₁ (fun j ↦ b * (1 - C.t j))
    (fun j ↦ hb.mul (ht j).sub_one)
  obtain ⟨_, t₃, h₃⟩ := make_part C.e (fun j ↦ (h₁ j).mono t₂.sub) (fun j ↦ b * C.t j)
    (fun j ↦ hb.mul (ht j))
  have r := (t₂.join t₃).sub
  obtain ⟨_, t₄, h₄⟩ := make₁ (fun x ↦ of fun i j ↦ C.partM (F x) b j i)
    (fun i j ↦ (hb.known _).mul ((h₁ j i C.e).mono r))
  exact ⟨_, ((t₁.join t₂).join t₃).join t₄, h₂.mono (t₃.join t₄).sub, h₃.mono t₄.sub,
    fun j i ↦ h₄ i j⟩

end TensorFit.Arith
