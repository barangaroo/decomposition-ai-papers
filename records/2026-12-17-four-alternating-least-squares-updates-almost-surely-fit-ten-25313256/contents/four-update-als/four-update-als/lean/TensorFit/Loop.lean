import TensorFit.Round

/-!
# Iterating the two frame updates

This file proves an all-length statement. The hypotheses consist of ordinary
nonsingularity tests, distinct parameters and nonvanishing seed coordinates.
There is no assumption on the span of the output.
-/

noncomputable section
namespace TensorFit
open Matrix

variable {I K : Type*} [Field K] [Fintype I] [DecidableEq I]

/-- The update constants, node sequence and second vectors waiting at the marks.
Only entries of index less than the prescribed run length will be used. -/
structure Plan (I K : Type*) where
  e : I
  c : K
  b : K
  a : K
  t : ℕ → K
  v : ℕ → I → K

namespace Plan

variable (P : Plan I K) (S : State I K)

def run : ℕ → State I K
  | 0 => S
  | n + 1 => (run n).advance P.e (P.t n) P.c P.b P.a (P.v n)

def x (n : ℕ) := (P.run S n).left P.e (P.t n) P.c P.a (P.v n)

def y (n : ℕ) := (P.run S n).right P.e (P.t n) P.c P.b P.a (P.v n)

/-- Per-round hypotheses on the two frames. -/
structure Good (m : ℕ) : Prop where
  hc : P.c ≠ 0
  hb : P.b ≠ 0
  valid : ∀ n < m, (P.run S n).Valid P.e (P.t n) P.c P.b P.a (P.v n)

/-- Induction invariant for fixed initial first columns p, q. -/
structure Invariant (R : State I K) (d p q : I → K) : Prop where
  hp : R.P.col P.e = p
  hq : R.Q.col P.e = q
  hL : Stable d (d * p) R.G R.H
  hR : Stable d (d * q) R.Gᵀ R.Hᵀ

variable {S P} {m n : ℕ} {d p q : I → K}

lemma Invariant.directions (inv : P.Invariant (P.run S n) d p q) (good : P.Good S m)
    (hn : n < m) (ht : ∀ i, P.t n ≠ d i) :
    Direction d (d * p) (P.t n) (P.x S n) ∧ Direction d (d * q) (P.t n) (P.y S n) := by
  obtain ⟨hL, hR⟩ := (good.valid n hn).extracts good.hc good.hb
  rw [inv.hp] at hL
  rw [inv.hq] at hR
  exact ⟨inv.hL.direction ht hL, inv.hR.direction ht hR⟩

lemma Good.invariant (good : P.Good S m) (h₀ : P.Invariant S d p q)
    (hsep : ∀ j : Fin m, ∀ i, P.t j ≠ d i) (hn : n ≤ m) :
    P.Invariant (P.run S n) d p q := by
  induction n with
  | zero => exact h₀
  | succ n ih =>
    have inv := ih (Nat.le_of_succ_le hn)
    obtain ⟨hx, hy⟩ := inv.directions good hn (hsep ⟨n, hn⟩)
    obtain ⟨hp, hq⟩ := (good.valid n hn).seeds good.hc good.hb
    rw [run]
    refine ⟨hp.trans inv.hp, hq.trans inv.hq, inv.hL.remove hx (P.y S n), ?_⟩
    simp only [State.advance, dropTerm_transpose]
    exact inv.hR.remove hy (P.x S n)

/-- Every diagonal slice is exactly representable by the pairs produced by the recurrence. -/
theorem Good.fit (good : P.Good S m)
    (hd : Function.Injective d) (hd₀ : ∀ i, d i ≠ 0)
    (ht : Function.Injective (fun j : Fin m ↦ P.t j))
    (hsep : ∀ j : Fin m, ∀ i, P.t j ≠ d i)
    (hsize : 2 * (Fintype.card I - 1) < m)
    (hp : ∀ i, S.P i P.e ≠ 0) (hq : ∀ i, S.Q i P.e ≠ 0)
    {u v : I → K} (hg : S.G = diagonal u) (hh : S.H = diagonal v)
    (hv : ∀ i, v i = d i * u i) (w : I → K) :
    ∃ z : Fin m → K, ∀ i k, ∑ j : Fin m, z j * (P.x S j i * P.y S j k) =
      if i = k then w i else 0 := by
  have h₀ : P.Invariant S d (S.P.col P.e) (S.Q.col P.e) := by
    refine ⟨rfl, rfl, ?_, ?_⟩
    · rw [hg, hh]
      exact Stable.diag hv _
    rw [hg, hh, diagonal_transpose, diagonal_transpose]
    exact Stable.diag hv _
  have dirs (j : Fin m) :=
    (good.invariant h₀ hsep j.isLt.le).directions good j.isLt (hsep j)
  exact fit_diagonal hd ht hsep (by simpa using hsize)
    (fun i ↦ mul_ne_zero (hd₀ i) (hp i)) (fun i ↦ mul_ne_zero (hd₀ i) (hq i))
    (fun j ↦ (dirs j).1) (fun j ↦ (dirs j).2) w

end Plan
end TensorFit
