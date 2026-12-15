import Upstream.AnthropicStatement
import Upstream.OpenAIVPVNP

/-! # Gate counts

Compares the two circuit-size notions in the upstream statement files.

* `computes_A_to_O`: an Anthropic circuit with `s` gates (`Statement.Computes f s`) gives an OpenAI
  gate table with `s` binary gates (`Project.Computes s f`).
* `computes_O_to_A`: an OpenAI table with `s` binary gates gives an Anthropic circuit with at most
  `5 * s + 1` gates. The factor covers leaves (OpenAI does not count variables and constants as
  gates, Anthropic does) and subtraction (OpenAI allows `a - b`, Anthropic only `+` and `*`, so
  `a - b` is built as `a + (-1) * b`).
-/

open MvPolynomial

namespace VPVNPBridge

universe u

open OAI.Computability.VPVNP.Valiant

variable {F : Type u} [Field F] {σ : Type}

def Valid (l : ℕ → MvPolynomial σ F) (n : ℕ) : Prop :=
  ∀ k < n, (∃ v : σ, l k = X v) ∨ (∃ a : F, l k = C a) ∨
    (∃ i < k, ∃ j < k, l k = l i + l j) ∨ (∃ i < k, ∃ j < k, l k = l i * l j)

def Step (l : ℕ → MvPolynomial σ F) (n : ℕ) (g : MvPolynomial σ F) : Prop :=
  (∃ v : σ, g = X v) ∨ (∃ a : F, g = C a) ∨
    (∃ i < n, ∃ j < n, g = l i + l j) ∨ (∃ i < n, ∃ j < n, g = l i * l j)

def Reach (S : Set (MvPolynomial σ F)) (n : ℕ) : Prop :=
  ∃ l : ℕ → MvPolynomial σ F, Valid l n ∧ ∀ g ∈ S, ∃ k < n, l k = g

theorem valid_snoc {l l' : ℕ → MvPolynomial σ F} {n : ℕ} {g : MvPolynomial σ F}
    (hl : Valid l n) (hg : Step l n g) (e : ∀ m < n, l' m = l m) (en : l' n = g) :
    Valid l' (n + 1) := by
  intro k hk
  by_cases hkn : k < n
  · rcases hl k hkn with ⟨v, h⟩ | ⟨a, h⟩ | ⟨i, hi, j, hj, h⟩ | ⟨i, hi, j, hj, h⟩
    · exact Or.inl ⟨v, by rw [e k hkn, h]⟩
    · exact Or.inr (Or.inl ⟨a, by rw [e k hkn, h]⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by
        rw [e k hkn, e i (hi.trans hkn), e j (hj.trans hkn), h]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by
        rw [e k hkn, e i (hi.trans hkn), e j (hj.trans hkn), h]⟩))
  · have hk' : k = n := by omega
    rw [hk']
    rcases hg with ⟨v, h⟩ | ⟨a, h⟩ | ⟨i, hi, j, hj, h⟩ | ⟨i, hi, j, hj, h⟩
    · exact Or.inl ⟨v, by rw [en, h]⟩
    · exact Or.inr (Or.inl ⟨a, by rw [en, h]⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by rw [en, e i hi, e j hj, h]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by rw [en, e i hi, e j hj, h]⟩))

theorem Reach.snoc {S : Set (MvPolynomial σ F)} {n : ℕ} (h : Reach S n) (g : MvPolynomial σ F)
    (hg : ∀ l : ℕ → MvPolynomial σ F, (∀ x ∈ S, ∃ k < n, l k = x) → Step l n g) :
    Reach (insert g S) (n + 1) := by
  obtain ⟨l, hl, hS⟩ := h
  refine ⟨fun k => if k < n then l k else g,
    valid_snoc hl (hg l hS) (fun m hm => by simp [hm]) (by simp), ?_⟩
  intro x hx
  rcases Set.mem_insert_iff.mp hx with rfl | hx
  · exact ⟨n, Nat.lt_succ_self n, by simp⟩
  · obtain ⟨k, hk, rfl⟩ := hS x hx
    exact ⟨k, Nat.lt_succ_of_lt hk, by simp [hk]⟩

theorem Reach.mono {S T : Set (MvPolynomial σ F)} {n : ℕ} (h : Reach S n) (hT : T ⊆ S) :
    Reach T n := by
  obtain ⟨l, hl, hS⟩ := h
  exact ⟨l, hl, fun g hg => hS g (hT hg)⟩

theorem Reach.leafC {S : Set (MvPolynomial σ F)} {n : ℕ} (h : Reach S n) (a : F) :
    Reach (insert (C a) S) (n + 1) :=
  h.snoc _ fun _ _ => Or.inr (Or.inl ⟨a, rfl⟩)

theorem Reach.leafX {S : Set (MvPolynomial σ F)} {n : ℕ} (h : Reach S n) (v : σ) :
    Reach (insert (X v) S) (n + 1) :=
  h.snoc _ fun _ _ => Or.inl ⟨v, rfl⟩

theorem Reach.add {S : Set (MvPolynomial σ F)} {n : ℕ} (h : Reach S n) {x y : MvPolynomial σ F}
    (hx : x ∈ S) (hy : y ∈ S) : Reach (insert (x + y) S) (n + 1) :=
  h.snoc _ fun l hl => by
    obtain ⟨i, hi, rfl⟩ := hl x hx
    obtain ⟨j, hj, rfl⟩ := hl y hy
    exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, rfl⟩))

theorem Reach.mul {S : Set (MvPolynomial σ F)} {n : ℕ} (h : Reach S n) {x y : MvPolynomial σ F}
    (hx : x ∈ S) (hy : y ∈ S) : Reach (insert (x * y) S) (n + 1) :=
  h.snoc _ fun l hl => by
    obtain ⟨i, hi, rfl⟩ := hl x hx
    obtain ⟨j, hj, rfl⟩ := hl y hy
    exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, rfl⟩))

theorem Reach.succ {S : Set (MvPolynomial σ F)} {n : ℕ} (h : Reach S n) : Reach S (n + 1) :=
  (h.leafC 0).mono (Set.subset_insert _ _)

/-- A value that is free in OpenAI's model: a variable, a scalar, or an earlier value. -/
def Avail (S : Set (MvPolynomial σ F)) (a : MvPolynomial σ F) : Prop :=
  (∃ j : σ, X j = a) ∨ (∃ c : F, C c = a) ∨ a ∈ S

theorem Reach.avail {S : Set (MvPolynomial σ F)} {n : ℕ} (h : Reach S n) {a : MvPolynomial σ F}
    (ha : Avail S a) : Reach (insert a S) (n + 1) := by
  rcases ha with ⟨j, rfl⟩ | ⟨c, rfl⟩ | ha
  · exact h.leafX j
  · exact h.leafC c
  · rw [Set.insert_eq_of_mem ha]; exact h.succ

theorem Avail.mono {S T : Set (MvPolynomial σ F)} {a : MvPolynomial σ F} (ha : Avail S a)
    (hST : S ⊆ T) : Avail T a := by
  rcases ha with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (hST h))

theorem Reach.gate {S : Set (MvPolynomial σ F)} {n : ℕ} (h : Reach S n)
    {a b g : MvPolynomial σ F} (ha : Avail S a) (hb : Avail S b)
    (hg : g = a + b ∨ g = a - b ∨ g = a * b) : Reach (insert g S) (n + 5) := by
  have h1 : Reach (insert a S) (n + 1) := h.avail ha
  have h2 : Reach (insert b (insert a S)) (n + 2) := h1.avail (hb.mono (Set.subset_insert _ _))
  have h3 : Reach (insert (C (-1)) (insert b (insert a S))) (n + 3) := h2.leafC (-1)
  have h4 : Reach (insert (C (-1) * b) (insert (C (-1)) (insert b (insert a S)))) (n + 4) :=
    h3.mul (by simp) (by simp)
  have sub : S ⊆ insert (C (-1) * b) (insert (C (-1)) (insert b (insert a S))) :=
    fun x hx => by simp [hx]
  rcases hg with rfl | rfl | rfl
  · exact (h4.add (x := a) (y := b) (by simp) (by simp)).mono
      (Set.insert_subset_insert sub)
  · have e : a - b = a + C (-1) * b := by simp [sub_eq_add_neg]
    rw [e]
    exact (h4.add (x := a) (y := C (-1) * b) (by simp) (by simp)).mono
      (Set.insert_subset_insert sub)
  · exact (h4.mul (x := a) (y := b) (by simp) (by simp)).mono
      (Set.insert_subset_insert sub)

/-- OpenAI `s` binary gates give at most `5 * s + 1` Anthropic gates. -/
theorem computes_O_to_A (f : MvPolynomial σ F) (s : ℕ)
    (h : Project.Computes s f) : Statement.Computes f (5 * s + 1) := by
  obtain ⟨v, hf, hv⟩ := h
  have key : ∀ i ≤ s, Reach {x | ∃ j : Fin s, j.val < i ∧ v j = x} (5 * i) := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨fun _ => 0, fun k hk => ?_, fun g hg => ?_⟩
      · simp at hk
      · obtain ⟨j, hj, _⟩ := hg
        exact absurd hj (Nat.not_lt_zero _)
    | succ i ih =>
      intro hi
      obtain ⟨a, b, ha, hb, hop⟩ := hv ⟨i, hi⟩
      have h5 : 5 * (i + 1) = 5 * i + 5 := by ring
      rw [h5]
      have := (ih (Nat.le_of_succ_le hi)).gate (g := v ⟨i, hi⟩) ha hb hop
      refine this.mono ?_
      rintro x ⟨j, hj, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
      · exact Set.mem_insert_of_mem _ ⟨j, hj, rfl⟩
      · have : j = ⟨i, hi⟩ := Fin.ext hj
        subst this
        exact Set.mem_insert _ _
  obtain ⟨l, hl, hS⟩ := (key s le_rfl).avail hf
  exact ⟨l, hl, hS f (Set.mem_insert _ _)⟩

/-- Anthropic gate count `s` gives OpenAI binary-gate count `s`. -/
theorem computes_A_to_O (f : MvPolynomial σ F) (s : ℕ)
    (h : Statement.Computes f s) : Project.Computes s f := by
  obtain ⟨l, hl, k, hk, rfl⟩ := h
  refine ⟨fun i => l i.val, ?_, ?_⟩
  · exact Or.inr (Or.inr ⟨⟨k, hk⟩, hk, rfl⟩)
  · intro i
    rcases hl i.val i.isLt with ⟨v, hv⟩ | ⟨a, ha⟩ | ⟨a, ha, b, hb, hab⟩ | ⟨a, ha, b, hb, hab⟩
    · exact ⟨X v, C 0, Or.inl ⟨v, rfl⟩, Or.inr (Or.inl ⟨0, rfl⟩), Or.inl (by simp [hv])⟩
    · exact ⟨C a, C 0, Or.inr (Or.inl ⟨a, rfl⟩), Or.inr (Or.inl ⟨0, rfl⟩), Or.inl (by simp [ha])⟩
    · exact ⟨l a, l b, Or.inr (Or.inr ⟨⟨a, ha.trans i.isLt⟩, ha, rfl⟩),
        Or.inr (Or.inr ⟨⟨b, hb.trans i.isLt⟩, hb, rfl⟩), Or.inl hab⟩
    · exact ⟨l a, l b, Or.inr (Or.inr ⟨⟨a, ha.trans i.isLt⟩, ha, rfl⟩),
        Or.inr (Or.inr ⟨⟨b, hb.trans i.isLt⟩, hb, rfl⟩), Or.inr (Or.inr hab)⟩

end VPVNPBridge

