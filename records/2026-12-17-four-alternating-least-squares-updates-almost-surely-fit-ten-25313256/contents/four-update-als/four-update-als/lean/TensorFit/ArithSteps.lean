import TensorFit.ArithMix

/-!
# Operation bounds for the remaining three updates

The two intermediate coefficient proposals and the last marked solve
are followed by corrections of the full normal equations. All counts
are valid even on a tensor outside the probability-one event.
-/

noncomputable section
namespace TensorFit.Arith
open Matrix Fintype Four

namespace Cost

def second (n i j : ℕ) :=
  mix n i j + solveScale n i + n * n + solveScale n i + solveScale n i + solveScale n i

def third (n i j : ℕ) := mix n i j + solve n n i

def last (n j : ℕ) := n * n * j + solve n (n * n) j

def complete (n k : ℕ) := n * n * k + repair n (n * n) k

end Cost

variable {Ω N I J : Type*} [Fintype N] [Fintype I] [Fintype J] [DecidableEq I]
    {s : Pool Ω} {T : Ω → Array3 N} {X Y Z : Ω → Slots N I J}
    {C : Config I J} (S : Start N I)

theorem Data.second [Project.Sweep I] (a : Data s T) (b : Ready s X) (ht : Nodes C) :
    Fill s (Cost.second (card N) (card I) (card J)) (fun x ↦ C.second S (T x) (X x)) := by
  have hg : Rational ((C.m + 1) * C.a) :=
    Rational.mul ⟨(card J : ℚ) + 1, by simp [Config.m]⟩ (rat_a C)
  obtain ⟨_, t₁, h₁⟩ := mix (F := fun x ↦ C.stepY S (T x) (X x)) ht (rat_a C)
    ((a S.h).tr.mixedSolve b.u b.v b.mark ht)
  obtain ⟨_, t₂, h₂⟩ := ((a S.h).tr.solveScale b.r (rat_a C)).after t₁.sub
  have p := t₁.join t₂
  obtain ⟨_, t₃, h₃⟩ := ((a S.h).tr.sub (a S.g).tr).after p.sub
  obtain ⟨_, t₄, h₄⟩ := h₃.solveScale (b.s'.mono (p.join t₃).sub) (rat_a C)
  have q := (p.join t₃).join t₄
  obtain ⟨_, t₅, h₅⟩ := ((a S.g).tr.solveScale b.g hg).after q.sub
  obtain ⟨_, t₆, h₆⟩ := ((a S.g).tr.solveScale b.k (rat_a C)).after (q.join t₅).sub
  have u := ((t₃.join t₄).join t₅).join t₆
  have m := h₁.mono (t₂.join u).sub
  exact ⟨_, (q.join t₅).join t₆, m.1, m.2.1, h₂.mono u.sub, h₄.mono (t₅.join t₆).sub,
    h₅.mono t₆.sub, h₆, m.2.2⟩

theorem Data.third [Project.Sweep I] (a : Data s T) (b : Ready s Y) (ht : Nodes C) :
    Fill s (Cost.third (card N) (card I) (card J)) (fun x ↦ C.third S (T x) (Y x)) := by
  obtain ⟨_, t₁, h₁⟩ := mix (F := fun x ↦ C.stepX S (T x) (Y x)) ht (rat_l C)
    ((a S.h).mixedSolve b.r b.s' b.mark ht)
  obtain ⟨_, t₂, h₂⟩ := ((a S.g).solve b.g).after t₁.sub
  have m := h₁.mono t₂.sub
  exact ⟨_, t₁.join t₂, stored_zero, stored_zero, m.1, m.2.1, h₂, stored_zero, m.2.2⟩

omit [DecidableEq I] [Fintype I] in
theorem Data.last [DecidableEq J] [Project.Sweep J] (a : Data s T) (b : Ready s X) (c : Ready s Y) :
    Fill s (Cost.last (card N) (card J))
      (fun x ↦ (Slots.finalTags (coefficients (T x) (X x).mark (Y x).mark) : Slots N I J)) := by
  obtain ⟨_, t₁, h₁⟩ := make₁ (fun x ↦ products (X x).mark (Y x).mark)
    (fun ij j ↦ (b.mark j ij.1).mul (c.mark j ij.2))
  obtain ⟨_, t₂, h₂⟩ := (a.unfold₃.mono t₁.sub).solve h₁
  unfold Cost.last
  rw [← Fintype.card_prod]
  exact ⟨_, t₁.join t₂, ready_final h₂⟩

variable [Project.Sweep I] [Project.Sweep J]

omit [DecidableEq I] in
theorem completion {D : Ω → Matrix N (N × N) ℝ} (a : Stored s D)
    (b : Ready s X) (c : Ready s Y) (d : Ready s Z) :
    Fill s (Cost.complete (card N) (card (Index I J)))
      (fun x ↦ Four.complete (D x) (X x) (Y x) (Z x)) := by
  obtain ⟨_, t₁, h₁⟩ := make₁ (fun x ↦ (X x).fullDesign (Y x))
    (fun ij j ↦ (b.flat ij.1 j).mul (c.flat ij.2 j))
  obtain ⟨_, t₂, h₂⟩ := (a.mono t₁.sub).repair h₁ (d.flat.mono t₁.sub)
  unfold Cost.complete
  rw [← Fintype.card_prod]
  exact ⟨_, t₁.join t₂, ready_pack h₂⟩

variable [DecidableEq N]

theorem Data.nextY (a : Data s T) (b : Ready s X) (ht : Nodes C) :
    Fill s (Cost.second (card N) (card I) (card J) + Cost.complete (card N) (card (Index I J)))
      (fun x ↦ nextY C S (T x) (X x)) := by
  obtain ⟨_, t₁, h₁⟩ := a.second S b ht
  obtain ⟨_, t₂, h₂⟩ := completion (a.unfold₂.mono t₁.sub) (b.mono t₁.sub) (ready_tags S) h₁
  exact ⟨_, t₁.join t₂, h₂⟩

theorem Data.nextX (a : Data s T) (b : Ready s Y) (ht : Nodes C) :
    Fill s (Cost.third (card N) (card I) (card J) + Cost.complete (card N) (card (Index I J)))
      (fun x ↦ nextX C S (T x) (Y x)) := by
  obtain ⟨_, t₁, h₁⟩ := a.third S b ht
  obtain ⟨_, t₂, h₂⟩ := completion (a.unfold₁.mono t₁.sub) (b.mono t₁.sub) (ready_tags S) h₁
  exact ⟨_, t₁.join t₂, h₂⟩

omit [DecidableEq N] [DecidableEq I] in
theorem Data.nextZ [DecidableEq J] (a : Data s T) (b : Ready s X) (c : Ready s Y) :
    Fill s (Cost.last (card N) (card J) + Cost.complete (card N) (card (Index I J)))
      (fun x ↦ nextZ (T x) (X x) (Y x)) := by
  obtain ⟨_, t₁, h₁⟩ := a.last b c
  obtain ⟨_, t₂, h₂⟩ := completion (a.unfold₃.mono t₁.sub) (b.mono t₁.sub) (c.mono t₁.sub) h₁
  exact ⟨_, t₁.join t₂, h₂⟩

end TensorFit.Arith
