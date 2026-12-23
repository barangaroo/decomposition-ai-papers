import TensorFit.Circuit
import Mathlib.Data.Fin.Tuple.Basic

/-!
# From a shared trace to a program with numbered registers

At length n each operand refers to an input, one of exactly n earlier
results, or a rational constant. The register numbered zero is the
newest one. The list of instructions and all references are fixed before
the data are read.
-/

noncomputable section
namespace TensorFit.Arith

inductive Arg (ι : Type*) (n : ℕ) where
  | input (i : ι)
  | reg (i : Fin n)
  | const (c : ℚ)

inductive Instruction (ι : Type*) (n : ℕ) where
  | add (a b : Arg ι n)
  | sub (a b : Arg ι n)
  | mul (a b : Arg ι n)
  | inv (a : Arg ι n)

inductive Program (ι : Type*) : ℕ → Type _ where
  | empty : Program ι 0
  | snoc {n} : Program ι n → Instruction ι n → Program ι (n + 1)

variable {ι Ω : Type*} {n k : ℕ} {s t : Pool Ω} {f : Wire Ω}

def Arg.read (a : Arg ι n) (x : ι → ℝ) (r : Fin n → ℝ) : ℝ :=
  match a with
  | .input i => x i
  | .reg i => r i
  | .const c => c

def Arg.lift : Arg ι n → Arg ι (n + 1)
  | .input i => .input i
  | .reg i => .reg i.succ
  | .const c => .const c

def Instruction.cost : Instruction ι n → ℕ
  | .inv _ => 2
  | _ => 1

def Instruction.eval (op : Instruction ι n) (x : ι → ℝ) (r : Fin n → ℝ) : ℝ :=
  match op with
  | .add a b => a.read x r + b.read x r
  | .sub a b => a.read x r - b.read x r
  | .mul a b => a.read x r * b.read x r
  | .inv a => if a.read x r = 0 then 0 else 1 / a.read x r

namespace Program

def cost : {n : ℕ} → Program ι n → ℕ
  | _, .empty => 0
  | _, .snoc p op => p.cost + op.cost

def values (x : ι → ℝ) : {n : ℕ} → Program ι n → Fin n → ℝ
  | _, .empty => Fin.elim0
  | _, .snoc p op => Fin.cons (op.eval x (p.values x)) (p.values x)

def read (p : Program ι n) (a : Arg ι n) (x : ι → ℝ) := a.read x (p.values x)

theorem size (p : Program ι n) : n ≤ p.cost := by
  induction p with
  | empty => exact Nat.zero_le _
  | snoc _ op ih =>
    have h : 1 ≤ op.cost := by cases op <;> simp [Instruction.cost]
    exact Nat.add_le_add ih h

theorem read_lift (p : Program ι n) (op : Instruction ι n) (a : Arg ι n) (x : ι → ℝ) :
    (p.snoc op).read a.lift x = p.read a x := by
  cases a <;> simp [read, Arg.lift, Arg.read, values]

theorem read_new (p : Program ι n) (op : Instruction ι n) (x : ι → ℝ) :
    (p.snoc op).read (.reg 0) x = op.eval x (p.values x) := by
  simp [read, Arg.read, values]

/-- One register reference works at every input in Ω. -/
def Supplies (p : Program ι n) (inlet : Ω → ι → ℝ) (s : Pool Ω) :=
  ∀ f ∈ s, ∃ a : Arg ι n, ∀ x, p.read a (inlet x) = f x

variable {p : Program ι n} {inlet : Ω → ι → ℝ}

theorem Supplies.arg (h : p.Supplies inlet s) (a : Known s f) :
    ∃ b : Arg ι n, ∀ x, p.read b (inlet x) = f x := by
  rcases a with h' | ⟨q, rfl⟩
  · exact h _ h'
  exact ⟨.const q, fun _ ↦ rfl⟩

theorem Supplies.snoc (h : p.Supplies inlet s) (op : Instruction ι n)
    (he : ∀ x, op.eval (inlet x) (p.values (inlet x)) = f x) :
    (p.snoc op).Supplies inlet (insert f s) := by
  intro g hg
  rcases Set.mem_insert_iff.mp hg with rfl | hy
  · exact ⟨.reg 0, fun x ↦ (p.read_new op _).trans (he x)⟩
  obtain ⟨a, ha⟩ := h _ hy
  exact ⟨a.lift, fun x ↦ (p.read_lift op a _).trans (ha x)⟩

theorem Supplies.gate (h : p.Supplies inlet s) (b : Gate s k f) :
    ∃ op : Instruction ι n, op.cost = k ∧ (p.snoc op).Supplies inlet (insert f s) := by
  cases b with
  | add a b =>
    obtain ⟨u, hu⟩ := h.arg a
    obtain ⟨v, hv⟩ := h.arg b
    exact ⟨.add u v, rfl, h.snoc _ fun x ↦ congrArg₂ (· + ·) (hu x) (hv x)⟩
  | sub a b =>
    obtain ⟨u, hu⟩ := h.arg a
    obtain ⟨v, hv⟩ := h.arg b
    exact ⟨.sub u v, rfl, h.snoc _ fun x ↦ congrArg₂ (· - ·) (hu x) (hv x)⟩
  | mul a b =>
    obtain ⟨u, hu⟩ := h.arg a
    obtain ⟨v, hv⟩ := h.arg b
    exact ⟨.mul u v, rfl, h.snoc _ fun x ↦ congrArg₂ (· * ·) (hu x) (hv x)⟩
  | @inv f a =>
    obtain ⟨u, hu⟩ := h.arg a
    refine ⟨.inv u, rfl, h.snoc _ ?_⟩
    intro x
    change (if p.read u (inlet x) = 0 then 0 else 1 / p.read u (inlet x)) = (f x)⁻¹
    rw [hu, one_div]
    split <;> simp_all only [inv_zero]

theorem Supplies.extend (h : p.Supplies inlet s) (a : Trace s k t) :
    ∃ m, ∃ q : Program ι m, q.cost ≤ p.cost + k ∧ q.Supplies inlet t := by
  induction a generalizing n with
  | nil => exact ⟨_, p, le_rfl, h⟩
  | op hg =>
    obtain ⟨op, e, h'⟩ := h.gate hg
    exact ⟨_, _, by rw [cost, e], h'⟩
  | join _ _ ih ij =>
    obtain ⟨_, _, e, h'⟩ := ih h
    obtain ⟨_, _, d, h''⟩ := ij h'
    exact ⟨_, _, by omega, h''⟩
  | pad _ he ih =>
    obtain ⟨_, _, d, h'⟩ := ih h
    exact ⟨_, _, by omega, h'⟩

end Program
end TensorFit.Arith
