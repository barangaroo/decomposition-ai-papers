import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Basic

/-!
# Fields reached by finitely many real radical operations

An extraction adjoins a real number whose prime power is already
available. This suffices for arbitrary positive integer root degrees.
All finitely many elements of the union belong to a common finite tower.
-/

noncomputable section
namespace TensorFit.Radical

inductive Tower (L : Subfield ℝ) : Subfield ℝ → Prop
  | base : Tower L L
  | step {F : Subfield ℝ} {p : ℕ} {a : ℝ} : Tower L F → p.Prime → a ^ p ∈ F →
      Tower L (Subfield.closure (insert a (F : Set ℝ)))

variable {L F G : Subfield ℝ}

lemma into_step (F : Subfield ℝ) (a : ℝ) :
    F ≤ Subfield.closure (insert a (F : Set ℝ)) :=
  fun _ h ↦ Subfield.subset_closure (Set.mem_insert_of_mem _ h)

lemma Tower.le (h : Tower L F) : L ≤ F := by
  induction h with
  | base => exact le_rfl
  | step _ _ _ ih => exact ih.trans (into_step _ _)

lemma Tower.combine (h : Tower L F) (g : Tower L G) :
    ∃ U, Tower L U ∧ F ≤ U ∧ G ≤ U := by
  induction h with
  | base => exact ⟨G, g, g.le, le_rfl⟩
  | @step F p a _ hp ha ih =>
    obtain ⟨U, hu, hf, hg⟩ := ih
    refine ⟨_, hu.step hp (hf ha), ?_, hg.trans (into_step _ _)⟩
    apply Subfield.closure_mono
    exact Set.insert_subset_insert (show (F : Set ℝ) ⊆ (U : Set ℝ) from hf)

/-- All values obtainable with real radicals and field operations. -/
def closure (L : Subfield ℝ) : Subfield ℝ where
  carrier := {x | ∃ F, Tower L F ∧ x ∈ F}
  one_mem' := ⟨_, .base, L.one_mem⟩
  zero_mem' := ⟨_, .base, L.zero_mem⟩
  add_mem' := by
    rintro x y ⟨F, h, hx⟩ ⟨G, g, hy⟩
    obtain ⟨U, u, hf, hg⟩ := h.combine g
    exact ⟨U, u, U.add_mem (hf hx) (hg hy)⟩
  neg_mem' := by
    rintro x ⟨F, h, hx⟩
    exact ⟨_, h, F.neg_mem hx⟩
  mul_mem' := by
    rintro x y ⟨F, h, hx⟩ ⟨G, g, hy⟩
    obtain ⟨U, u, hf, hg⟩ := h.combine g
    exact ⟨U, u, U.mul_mem (hf hx) (hg hy)⟩
  inv_mem' := by
    rintro x ⟨F, h, hx⟩
    exact ⟨_, h, F.inv_mem hx⟩

theorem subset (L : Subfield ℝ) : L ≤ closure L := fun _ h ↦ ⟨L, .base, h⟩

theorem root {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : x ^ n ∈ closure L) : x ∈ closure L := by
  induction n using Nat.recOnMul generalizing x with
  | zero => exact (lt_irrefl 0 hn).elim
  | one => simpa using hx
  | prime p hp =>
    obtain ⟨F, h, h'⟩ := hx
    exact ⟨_, h.step hp h', Subfield.subset_closure (Set.mem_insert _ _)⟩
  | mul a b ha hb =>
    rw [pow_mul] at hx
    obtain ⟨u, v⟩ := mul_ne_zero_iff.mp hn.ne'
    exact ha (Nat.pos_of_ne_zero u) (hb (Nat.pos_of_ne_zero v) hx)

theorem least (h : L ≤ F)
    (hroot : ∀ (x : ℝ) (n : ℕ), 0 < n → x ^ n ∈ F → x ∈ F) : closure L ≤ F := by
  have all (G : Subfield ℝ) (hg : Tower L G) : G ≤ F := by
    induction hg with
    | base => exact h
    | step _ hp ha ih =>
      exact Subfield.closure_le.mpr (Set.insert_subset (hroot _ _ hp.pos (ih ha)) ih)
  rintro _ ⟨G, hg, hx⟩
  exact all G hg hx

theorem finite {I : Type*} [Fintype I] {v : I → ℝ} (h : ∀ i, v i ∈ closure L) :
    ∃ F, Tower L F ∧ ∀ i, v i ∈ F := by
  classical
  have go (s : Finset I) : ∃ F, Tower L F ∧ ∀ i ∈ s, v i ∈ F := by
    induction s using Finset.induction_on with
    | empty => exact ⟨L, .base, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨F, f, hF⟩ := ih
      obtain ⟨G, g, hG⟩ := h i
      obtain ⟨U, u, hf, hg⟩ := f.combine g
      refine ⟨U, u, fun j hj ↦ ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hg hG
      exact hf (hF j hj)
  simpa using go Finset.univ

end TensorFit.Radical
