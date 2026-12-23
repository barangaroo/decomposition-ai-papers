import TensorFit.Total
import TensorFit.ArithProjection

/-!
# The input wires, structured initialization and first solve
-/

noncomputable section
namespace TensorFit.Arith
open Matrix Fintype Four

variable {Ω N I J : Type*} {s t : Pool Ω} {T : Ω → Array3 N} {X : Ω → Slots N I J}

/-- The inputs are exactly the tensor entries. -/
def inputs (N : Type*) : Pool (Array3 N) :=
  Set.range fun ijk : N × N × N ↦ fun T : Array3 N ↦ T ijk.1 ijk.2.1 ijk.2.2

def Data (s : Pool Ω) (T : Ω → Array3 N) : Prop :=
  ∀ k, Stored s fun x ↦ T x k

theorem data_inputs (N : Type*) : Data (inputs N) id :=
  fun k i j ↦ Or.inl ⟨(k, i, j), rfl⟩

theorem Data.mono (a : Data s T) (h : s ⊆ t) : Data t T := fun k ↦ (a k).mono h

theorem Data.unfold₁ (a : Data s T) : Stored s (fun x ↦ unfold1 (T x)) :=
  fun i jk ↦ a jk.2 i jk.1

theorem Data.unfold₂ (a : Data s T) : Stored s (fun x ↦ unfold2 (T x)) :=
  fun j ik ↦ a ik.2 ik.1 j

theorem Data.unfold₃ (a : Data s T) : Stored s (fun x ↦ unfold3 (T x)) :=
  fun k ij ↦ a k ij.1 ij.2

/-- Availability of the *whole* slot matrix, including marks. -/
structure Ready (s : Pool Ω) (X : Ω → Slots N I J) : Prop where
  u : Stored s (fun x ↦ (X x).u)
  v : Stored s (fun x ↦ (X x).v)
  r : Stored s (fun x ↦ (X x).r)
  s' : Stored s (fun x ↦ (X x).s)
  g : Stored s (fun x ↦ (X x).g)
  k : Stored s (fun x ↦ (X x).k)
  mark : ∀ j, HaveVec s (fun x ↦ (X x).mark j)

theorem Ready.flat (a : Ready s X) : Stored s (fun x ↦ (X x).flat) := by
  intro i j
  rcases j with (j|j|j|j|j|j|j)
  · exact a.u i j
  · exact a.v i j
  · exact a.r i j
  · exact a.s' i j
  · exact a.g i j
  · exact a.k i j
  exact a.mark j i

theorem ready_of_flat (a : Stored s (fun x ↦ (X x).flat)) : Ready s X := by
  refine ⟨fun i j ↦ a i (.inl j), fun i j ↦ a i (.inr (.inl j)),
    fun i j ↦ a i (.inr (.inr (.inl j))), fun i j ↦ a i (.inr (.inr (.inr (.inl j)))),
    fun i j ↦ a i (.inr (.inr (.inr (.inr (.inl j))))),
    fun i j ↦ a i (.inr (.inr (.inr (.inr (.inr (.inl j)))))), ?_⟩
  exact fun j i ↦ a i (.inr (.inr (.inr (.inr (.inr (.inr j))))))

theorem Ready.mono (a : Ready s X) (h : s ⊆ t) : Ready t X :=
  ready_of_flat (a.flat.mono h)

theorem ready_pack {M : Ω → Matrix N (Index I J) ℝ} (a : Stored s M) :
    Ready s (fun x ↦ Slots.pack (M x)) := by
  apply ready_of_flat
  simpa only [Slots.flat_pack] using a

theorem ready_final {M : Ω → Matrix N J ℝ} (a : Stored s M) :
    Ready s (fun x ↦ (Slots.finalTags (M x) : Slots N I J)) :=
  ⟨stored_zero, stored_zero, stored_zero, stored_zero, stored_zero, stored_zero, a.col⟩

def Fill (s : Pool Ω) (n : ℕ) (X : Ω → Slots N I J) :=
  Within s n (fun t ↦ Ready t X)

def Rational (a : ℝ) : Prop := ∃ q : ℚ, a = q

namespace Rational

variable {a b : ℝ}

theorem known (h : Rational a) (s : Pool Ω) : Known s (fun _ ↦ a) := by
  obtain ⟨q, rfl⟩ := h
  exact known_rat _ _

theorem mul (ha : Rational a) (hb : Rational b) : Rational (a * b) := by
  obtain ⟨q, rfl⟩ := ha
  obtain ⟨p, rfl⟩ := hb
  exact ⟨q * p, by simp⟩

theorem sub_one (ha : Rational a) : Rational (1 - a) := by
  obtain ⟨q, rfl⟩ := ha
  exact ⟨1 - q, by simp⟩

end Rational

def Nodes (C : Config I J) := ∀ j, Rational (C.t j)

theorem nodes {r : ℕ} (hr : 0 < r) : Nodes (standard hr) :=
  fun j ↦ ⟨(j.val + 1 : ℚ) / (2 * r), by simp [standard]⟩

variable (C : Config I J) (S : Start N I)

section Init
variable [DecidableEq N]

theorem ready_initial : Ready s (fun _ ↦ C.initial S) := by
  have h : Stored s (fun _ ↦ S.W) := by
    intro i j
    by_cases e : i = S.idx j
    · simpa [Start.W, e] using known_one s
    simpa [Start.W, e] using known_zero s
  exact ⟨h, h, h, h, h, h, fun _ ↦ h.col C.e⟩

theorem ready_tags : Ready s (fun _ ↦ (Slots.tags S : Slots N I J)) := by
  have h (k i : N) : Known s (fun _ ↦ if i = k then (1 : ℝ) else 0) := by
    split <;> first | exact known_one _ | exact known_zero _
  refine ⟨fun i _ ↦ h _ i, fun i _ ↦ h _ i, fun i _ ↦ h _ i, fun i _ ↦ h _ i,
    fun i _ ↦ h _ i, ?_, fun _ i ↦ h _ i⟩
  intro i j
  by_cases e : i = S.g
  · simpa [Slots.tags, e, S.distinct] using known_one s
  simpa [Slots.tags, e] using h S.h i

end Init

variable [Fintype J]

theorem rat_c : Rational C.c :=
  ⟨((card J : ℚ) + 4)⁻¹, by simp [Config.c, Config.m]⟩

theorem rat_a : Rational C.a :=
  ⟨((card J : ℚ) + 2)⁻¹, by simp [Config.a, Config.m]⟩

theorem rat_l : Rational C.l :=
  ⟨(card J : ℚ)⁻¹, by simp [Config.l, Config.m]⟩

theorem rat_w [DecidableEq I] (i : I) : Rational (C.w i) := by
  by_cases h : i = C.e
  · exact ⟨1, by simp [Config.w, h]⟩
  exact ⟨1 + (card J : ℚ) / 2, by simp [Config.w, Config.m, h]⟩

variable [Fintype I] [Fintype N] [DecidableEq N] [DecidableEq I]

theorem Data.first (a : Data s T) :
    Fill s (card N * card (Index I J) * 2) (fun x ↦ C.first S (T x)) := by
  have h (k : N) : Stored s (fun x ↦ T x k * S.W) := by
    intro i j
    simp only [S.select]
    exact a k i (S.idx j)
  have hc := (rat_c C).known s
  have hg : Rational ((C.m + 3) * C.c) :=
    Rational.mul ⟨(card J : ℚ) + 3, by simp [Config.m]⟩ (rat_c C)
  have hr (i : N) (j : I) :
      Fetch s 2 (fun x ↦ (C.c • (T x S.h * S.W * diagonal C.w)) i j) := by
    obtain ⟨_, t₁, b⟩ := (h S.h i j).mul ((rat_w C j).known s)
    obtain ⟨_, t₂, d⟩ := (t₁.keep hc).mul b
    simp only [Matrix.smul_apply, smul_eq_mul, mul_diagonal]
    exact ⟨_, t₁.join t₂, d⟩
  obtain ⟨_, t, b⟩ := make (s := s) (n := 2) (fun x ↦ (C.first S (T x)).flat) (by
    intro i j
    rcases j with (j|j|j|j|j|j|j)
    · exact (hc.mul (h S.h i j)).le (by decide)
    · obtain ⟨_, t₁, b⟩ := (h S.h i j).sub (h S.g i j)
      obtain ⟨_, t₂, d⟩ := (t₁.keep hc).mul b
      exact ⟨_, t₁.join t₂, d⟩
    · exact hr i j
    · exact hr i j
    · exact ((hg.known s).mul (h S.g i j)).le (by decide)
    · exact (hc.mul (h S.g i j)).le (by decide)
    exact (hc.mul (h S.h i C.e)).le (by decide))
  exact ⟨_, t, ready_of_flat b⟩

end TensorFit.Arith
