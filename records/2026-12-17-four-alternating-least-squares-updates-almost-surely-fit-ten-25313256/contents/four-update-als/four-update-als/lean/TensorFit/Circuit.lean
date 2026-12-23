import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Exact arithmetic with shared intermediate results

A wire is its value as a function on the whole input space. Circuits
are finite derivations adding one such function per gate. This forces
the same choices of operands at every input. Rational constants are free.
A total reciprocal costs two operations for a zero test and a division.
-/

noncomputable section
namespace TensorFit.Arith

abbrev Wire (Ω : Type*) := Ω → ℝ
abbrev Pool (Ω : Type*) := Set (Wire Ω)

variable {Ω : Type*} {s t u : Pool Ω} {f g : Wire Ω} {m n : ℕ}

/-- Input wires, previous gate outputs or a single rational constant. -/
def Known (s : Pool Ω) (f : Wire Ω) : Prop :=
  f ∈ s ∨ ∃ c : ℚ, f = fun _ ↦ (c : ℝ)

theorem Known.mono (h : Known s f) (hs : s ⊆ t) : Known t f := h.imp_left (fun h₀ ↦ hs h₀)

theorem known_rat (s : Pool Ω) (c : ℚ) : Known s (fun _ ↦ (c : ℝ)) :=
  Or.inr ⟨c, rfl⟩

theorem known_zero (s : Pool Ω) : Known s (fun _ ↦ (0 : ℝ)) := by
  simpa using known_rat s 0

theorem known_one (s : Pool Ω) : Known s (fun _ ↦ (1 : ℝ)) := by
  simpa using known_rat s 1

inductive Gate (s : Pool Ω) : ℕ → Wire Ω → Prop
  | add {a b} : Known s a → Known s b → Gate s 1 (fun x ↦ a x + b x)
  | sub {a b} : Known s a → Known s b → Gate s 1 (fun x ↦ a x - b x)
  | mul {a b} : Known s a → Known s b → Gate s 1 (fun x ↦ a x * b x)
  | inv {a} : Known s a → Gate s 2 (fun x ↦ (a x)⁻¹)

theorem Gate.mono (h : Gate s n f) (hs : s ⊆ t) : Gate t n f := by
  cases h with
  | add a b => exact .add (a.mono hs) (b.mono hs)
  | sub a b => exact .sub (a.mono hs) (b.mono hs)
  | mul a b => exact .mul (a.mono hs) (b.mono hs)
  | inv a => exact .inv (a.mono hs)

/-- A bound on the cost of a straight-line computation, including all named outputs. -/
inductive Trace : Pool Ω → ℕ → Pool Ω → Prop
  | nil (s : Pool Ω) : Trace s 0 s
  | op {s : Pool Ω} {n : ℕ} {f : Wire Ω} : Gate s n f → Trace s n (insert f s)
  | join {s t u : Pool Ω} {m n : ℕ} : Trace s m t → Trace t n u → Trace s (m + n) u
  | pad {s t : Pool Ω} {m n : ℕ} : Trace s m t → m ≤ n → Trace s n t

namespace Trace

theorem sub (h : Trace s n t) : s ⊆ t := by
  induction h with
  | nil => exact Set.Subset.rfl
  | op => exact Set.subset_insert _ _
  | join _ _ ih ij => exact ih.trans ij
  | pad _ _ ih => exact ih

theorem keep (h : Trace s n t) (a : Known s f) : Known t f := a.mono h.sub

theorem union (h : Trace s n t) (u : Pool Ω) : Trace (s ∪ u) n (t ∪ u) := by
  induction h with
  | nil => exact .nil _
  | op a =>
    rw [Set.insert_union]
    exact .op (a.mono Set.subset_union_left)
  | join _ _ ih ij => exact ih.join ij
  | pad _ h ih => exact ih.pad h

end Trace

def Within (s : Pool Ω) (n : ℕ) (P : Pool Ω → Prop) := ∃ t, Trace s n t ∧ P t

def Fetch (s : Pool Ω) (n : ℕ) (f : Wire Ω) := Within s n (fun t ↦ Known t f)

theorem Gate.fetch (h : Gate s n f) : Fetch s n f :=
  ⟨_, .op h, Or.inl (Set.mem_insert _ _)⟩

theorem Known.fetch (h : Known s f) : Fetch s 0 f := ⟨_, .nil _, h⟩

theorem Known.add (a : Known s f) (b : Known s g) :
    Fetch s 1 (fun x ↦ f x + g x) := (Gate.add a b).fetch

theorem Known.sub (a : Known s f) (b : Known s g) :
    Fetch s 1 (fun x ↦ f x - g x) := (Gate.sub a b).fetch

theorem Known.mul (a : Known s f) (b : Known s g) :
    Fetch s 1 (fun x ↦ f x * g x) := (Gate.mul a b).fetch

theorem Known.inv (a : Known s f) : Fetch s 2 (fun x ↦ (f x)⁻¹) := (Gate.inv a).fetch

variable {P Q : Pool Ω → Prop}

theorem Within.le (h : Within s m P) (bound : m ≤ n) : Within s n P := by
  obtain ⟨t, t₁, t₂⟩ := h
  exact ⟨t, t₁.pad bound, t₂⟩

theorem Within.map (h : Within s n P) (e : ∀ t, P t → Q t) : Within s n Q := by
  obtain ⟨t, a, b⟩ := h
  exact ⟨t, a, e t b⟩

theorem Within.after (h : Within s n P) (incl : s ⊆ t)
    (ho : ∀ p q, p ⊆ q → P p → P q) : Within t n P := by
  obtain ⟨r, a, b⟩ := h
  have ht := a.union t
  rw [Set.union_eq_self_of_subset_left incl] at ht
  exact ⟨_, ht, ho _ _ Set.subset_union_left b⟩

theorem Fetch.after (h : Fetch s n f) (incl : s ⊆ t) : Fetch t n f :=
  Within.after h incl fun _ _ he h₀ ↦ h₀.mono he

theorem Fetch.le (h : Fetch s m f) (b : m ≤ n) : Fetch s n f := Within.le h b

variable {I : Type*}

theorem batch [Fintype I] {P : I → Pool Ω → Prop}
    (action : ∀ i, Within s n (P i)) (ho : ∀ i p q, p ⊆ q → P i p → P i q) :
    Within s (Fintype.card I * n) fun t ↦ ∀ i, P i t := by
  classical
  have go (A : Finset I) : Within s (A.card * n) fun t ↦ ∀ i ∈ A, P i t := by
    induction A using Finset.induction_on with
    | empty =>
      rw [Finset.card_empty, zero_mul]
      exact ⟨_, .nil _, by simp⟩
    | @insert i A hi ih =>
      obtain ⟨t, a, b⟩ := ih
      obtain ⟨u, c, d⟩ := (action i).after a.sub (ho i)
      rw [Finset.card_insert_of_notMem hi, Nat.add_mul, one_mul]
      refine ⟨_, a.join c, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with h | h
      · exact h.symm ▸ d
      exact ho j _ _ c.sub (b j h)
  simpa using go Finset.univ

theorem tabulate [Fintype I] (v : I → Wire Ω) (action : ∀ i, Fetch s n (v i)) :
    Within s (Fintype.card I * n) fun t ↦ ∀ i, Known t (v i) :=
  batch (P := fun i t ↦ Known t (v i)) action fun _ _ _ hsub h ↦ h.mono hsub

theorem sum [Fintype I] (v : I → Wire Ω) (h : ∀ i, Known s (v i)) :
    Fetch s (Fintype.card I) fun x ↦ ∑ i, v i x := by
  classical
  have go (A : Finset I) : Fetch s A.card fun x ↦ ∑ i ∈ A, v i x := by
    induction A using Finset.induction_on with
    | empty => simpa using (known_zero s).fetch
    | @insert i A hi ih =>
      obtain ⟨t, a, b⟩ := ih
      obtain ⟨u, c, d⟩ := (a.keep (h i)).add b
      simp only [Finset.card_insert_of_notMem hi, Finset.sum_insert hi]
      exact ⟨_, a.join c, d⟩
  simpa using go Finset.univ

theorem sum_of [Fintype I] (v : I → Wire Ω) (action : ∀ i, Fetch s n (v i)) :
    Fetch s (Fintype.card I * (n + 1)) fun x ↦ ∑ i, v i x := by
  obtain ⟨t, a, b⟩ := tabulate v action
  obtain ⟨u, c, d⟩ := sum v b
  rw [Nat.mul_add, mul_one]
  exact ⟨_, a.join c, d⟩

end TensorFit.Arith
