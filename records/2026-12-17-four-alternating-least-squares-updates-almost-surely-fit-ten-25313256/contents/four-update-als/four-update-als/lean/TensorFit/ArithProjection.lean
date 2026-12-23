import TensorFit.ArithMatrix

/-!
# Circuits for full and singular least-squares problems

Cost arguments use the number of observations, predictors and response
rows. The solve with the zero-on-singular inverse and the correction
valid at arbitrary rank have separate counts.
-/

noncomputable section
namespace TensorFit.Arith
open Matrix Fintype Project

namespace Cost

/-- Adjoin one direction to the orthogonal projection. -/
def next (n i : ℕ) :=
  i * (n * 2) + i * (i * 2) + i + n * (i * 2) + n * 2 + 2 +
    i * i + i * i + i * i

def scan (n i : ℕ) := i * next n i

def defect (i : ℕ) := i * (i * (2 + 1) + 1)

def inverse (n i : ℕ) :=
  scan n i + i * i * (n * 2) + i * i * (i * 2) + defect i + 2 + 1 + 1 + i * i

def solve (r n i : ℕ) := inverse n i + r * i * (n * 2) + r * i * (i * 2)

def repair (r n i : ℕ) :=
  scan n i + r * n * (i * 2) + r * n + r * i * (n * 2) + r * i * (i * 2) + r * i

end Cost

variable {Ω N I R : Type*} [Fintype N] [Fintype I] [DecidableEq I]
    {s : Pool Ω} {Y : Ω → Matrix N I ℝ} {F : Ω → Matrix I I ℝ}

theorem Stored.next (a : Stored s Y) (b : Stored s F) (i : I) :
    Make s (Cost.next (card N) (card I)) (fun x ↦ Project.next (Y x) (F x) i) := by
  obtain ⟨_, t₁, h₁⟩ := a.tr.mulVec (a.col i)
  obtain ⟨_, t₂, h₂⟩ := (b.mono t₁.sub).mulVec h₁
  obtain ⟨_, t₃, h₃⟩ := (haveVec_single i).sub h₂
  have t := (t₁.join t₂).join t₃
  obtain ⟨_, t₄, h₄⟩ := (a.mono t.sub).mulVec h₃
  obtain ⟨_, t₅, h₅⟩ := h₄.dot h₄
  obtain ⟨_, t₆, h₆⟩ := h₅.inv
  have u := (t₄.join t₅).join t₆
  have d := h₃.mono u.sub
  obtain ⟨_, t₇, h₇⟩ := d.outer d
  obtain ⟨_, t₈, h₈⟩ := h₇.scale (t₇.keep h₆)
  have r := ((((t.join t₄).join t₅).join t₆).join t₇).join t₈
  obtain ⟨_, t₉, h₉⟩ := (b.mono r.sub).add h₈
  exact ⟨_, r.join t₉, h₉⟩

theorem Stored.scan (a : Stored s Y) (l : List I) :
    Make s (l.length * Cost.next (card N) (card I)) (fun x ↦ Project.scan (Y x) l) := by
  induction l with
  | nil =>
    rw [List.length_nil, zero_mul]
    exact ⟨_, .nil _, stored_zero⟩
  | cons i t ih =>
    obtain ⟨_, u, h⟩ := ih
    obtain ⟨_, v, h'⟩ := (a.mono u.sub).next h i
    rw [List.length_cons, Nat.succ_mul]
    exact ⟨_, u.join v, h'⟩

theorem Stored.solver [Sweep I] (a : Stored s Y) :
    Make s (Cost.scan (card N) (card I)) (fun x ↦ gramSolver (Y x)) := by
  simpa only [List.length_reverse, Sweep.length, gramSolver, Cost.scan] using
    a.scan (Sweep.order (I := I)).reverse

omit [Fintype N] in
theorem Stored.defect (a : Stored s F) :
    Fetch s (Cost.defect (card I)) (fun x ↦ Project.defect (F x)) := by
  unfold Project.defect
  refine sum_of (fun i x ↦ ∑ j, (F x i j - (1 : Matrix I I ℝ) i j) ^ 2) ?_
  intro i
  refine sum_of (fun j x ↦ (F x i j - (1 : Matrix I I ℝ) i j) ^ 2) ?_
  intro j
  obtain ⟨_, t, h⟩ := (a i j).sub (stored_one i j)
  obtain ⟨_, u, h'⟩ := h.mul h
  simp only [sq]
  exact ⟨_, t.join u, h'⟩

theorem Stored.inverse [Sweep I] (a : Stored s Y) :
    Make s (Cost.inverse (card N) (card I)) (fun x ↦ ((Y x)ᵀ * Y x)⁻¹) := by
  obtain ⟨_, t₁, h₁⟩ := a.solver
  have b := a.mono t₁.sub
  obtain ⟨_, t₂, h₂⟩ := b.tr.mul b
  obtain ⟨_, t₃, h₃⟩ := h₂.mul (h₁.mono t₂.sub)
  obtain ⟨_, t₄, h₄⟩ := h₃.defect
  obtain ⟨_, t₅, h₅⟩ := h₄.inv
  obtain ⟨_, t₆, h₆⟩ := (t₅.keep h₄).mul h₅
  obtain ⟨_, t₇, h₇⟩ := (known_one _).sub h₆
  have t := ((((t₂.join t₃).join t₄).join t₅).join t₆).join t₇
  obtain ⟨_, t₈, h₈⟩ := (h₁.mono t.sub).scale h₇
  simp_rw [Project.inverse]
  have u := (((((t₁.join t₂).join t₃).join t₄).join t₅).join t₆).join t₇
  exact ⟨_, u.join t₈, h₈⟩

variable [Fintype R] [Sweep I] {X : Ω → Matrix R I ℝ} {T : Ω → Matrix R N ℝ}

theorem Stored.solve (a : Stored s T) (b : Stored s Y) :
    Make s (Cost.solve (card R) (card N) (card I)) (fun x ↦ TensorFit.solve (T x) (Y x)) := by
  obtain ⟨_, t₁, h₁⟩ := b.inverse
  obtain ⟨_, t₂, h₂⟩ := (a.mono t₁.sub).mul (b.mono t₁.sub)
  obtain ⟨_, t₃, h₃⟩ := h₂.mul (h₁.mono t₂.sub)
  exact ⟨_, (t₁.join t₂).join t₃, h₃⟩

theorem Stored.repair (a : Stored s T) (b : Stored s Y) (c : Stored s X) :
    Make s (Cost.repair (card R) (card N) (card I))
      (fun x ↦ Project.repair (T x) (Y x) (X x)) := by
  obtain ⟨_, t₁, h₁⟩ := b.solver
  obtain ⟨_, t₂, h₂⟩ := (c.mono t₁.sub).mul (b.tr.mono t₁.sub)
  obtain ⟨_, t₃, h₃⟩ := (a.mono (t₁.join t₂).sub).sub h₂
  obtain ⟨_, t₄, h₄⟩ := h₃.mul (b.mono ((t₁.join t₂).join t₃).sub)
  obtain ⟨_, t₅, h₅⟩ := h₄.mul (h₁.mono ((t₂.join t₃).join t₄).sub)
  have t := (((t₁.join t₂).join t₃).join t₄).join t₅
  obtain ⟨_, t₆, h₆⟩ := (c.mono t.sub).add h₅
  exact ⟨_, t.join t₆, h₆⟩

end TensorFit.Arith
