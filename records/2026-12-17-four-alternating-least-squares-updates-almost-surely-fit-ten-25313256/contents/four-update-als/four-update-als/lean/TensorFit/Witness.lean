import TensorFit.Diagonal

/-!
# Persistence of the diagonal test through arbitrarily many alternating steps
-/

noncomputable section
namespace TensorFit.Witness
open Matrix

variable {I K : Type*} [Field K] [Fintype I] [DecidableEq I]

/-- A diagonal matrix with no zero entry on its diagonal. -/
def FrameTest (A : Matrix I I K) : Prop := ∃ u, Regular u ∧ A = diagonal u

lemma FrameTest.det {A : Matrix I I K} (h : FrameTest A) : IsUnit A.det := by
  obtain ⟨u, hu, rfl⟩ := h
  exact hu.det

lemma FrameTest.next {A : Matrix I I K} {d : I → K} {c : K}
    (h : FrameTest A) (hd : Regular d) (hc : c ≠ 0) :
    FrameTest (frame (diagonal d) c A) := by
  obtain ⟨u, hu, rfl⟩ := h
  exact ⟨_, regularFrame hu hd hc, diagFrame hu d c⟩

lemma FrameTest.afterReset {A : Matrix I I K} {d : I → K} {b c : K}
    (h : FrameTest A) (hd : Regular d) (hb : b ≠ 0) (hc : c ≠ 0) :
    FrameTest (State.reset (diagonal d) A b c) := by
  rw [State.reset, diagonal_transpose]
  exact (h.next hd hb).next hd hc

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- The simultaneous specialization of both slices and the active frames. -/
def Test (S : State I K) : Prop :=
  (∃ g, (∀ i, 0 < g i) ∧ S.G = diagonal g) ∧
  (∃ h, (∀ i, h i < 0) ∧ S.H = diagonal h) ∧ FrameTest S.P ∧ FrameTest S.Q

lemma wing {A : Matrix I I K} {h d : I → K} {b c z t a : K}
    (hA : FrameTest A) (hh : ∀ i, h i < 0) (hd : ∀ i, d i < 0)
    (hb : 0 < b) (hc : 0 < c) (ha : 0 < a) (ht : 0 < t) (hz : z ≠ 0) (e : I) :
    Ready (diagonal h) (diagonal d) A e t c a (Pi.single e z) ∧
    keep (diagonal h) (diagonal d) A e t c a (Pi.single e z) =
      Pi.single e (a * h e / (t * z)) ∧
    FrameTest (mix (diagonal h) (diagonal d) A e c b a (Pi.single e z)) := by
  obtain ⟨u, hu, rfl⟩ := hA
  have hd' : Regular d := fun i ↦ (hd i).ne
  have hy := regularFrame hu hd' hc.ne'
  have hkeep := diagKeep hu hd' hc.ne' hz h e t a
  refine ⟨⟨hu.det, ?_, ?_, ?_⟩, hkeep, ?_⟩
  · rw [diagonal_transpose, diagFrame hu]
    exact hy.det
  · rw [diagonal_transpose, diagFrame hu, diagonal_updateCol_single]
    exact (hy.upd e hz).det
  · rw [hkeep]
    intro he
    have h₀ : a * h e / (t * z) = 0 := by simpa using congrFun he e
    exact (div_ne_zero (mul_ne_zero ha.ne' (hh e).ne) (mul_ne_zero ht.ne' hz)) h₀
  · rw [diagMix hu hd' hc.ne' hz]
    refine ⟨_, ?_, rfl⟩
    intro i
    refine div_ne_zero ?_ (hy i)
    have hi := mul_neg_of_pos_of_neg hb (hd i)
    split
    · exact (by simpa using hi.ne)
    exact (add_neg hi (mul_neg_of_pos_of_neg ha (hh i))).ne

lemma diagRemainder {g : I → K} {x y r : K} (hg : ∀ i, 0 < g i)
    (hr : 0 < r) (hxy : x * y < 0) (e : I) :
    IsUnit (remainder (diagonal g) r (Pi.single e x) (Pi.single e y)).det := by
  rw [remainder, outer_single, ← diagonal_smul, diagonal_sub]
  apply Regular.det
  intro i
  have hi := mul_pos hr (hg i)
  change r * g i - (Pi.single e (x * y) : I → K) i ≠ 0
  by_cases he : i = e
  · subst i
    rw [Pi.single_eq_same]
    exact (sub_pos.mpr (hxy.trans hi)).ne'
  rw [Pi.single_eq_of_ne he, sub_zero]
  exact hi.ne'

theorem Test.step {S : State I K} {b c z t a : K}
    (hS : Test S) (hb : 0 < b) (hc : 0 < c) (ha : 0 < a) (ha' : a < 1)
    (ht : 0 < t) (ht' : t < 1) (hz : z ≠ 0) (e : I) :
    S.Safe e t c b a (Pi.single e z) ∧ Test (S.advance e t c b a (Pi.single e z)) := by
  obtain ⟨⟨g, hg, hG⟩, ⟨h, hh, hH⟩, hP, hQ⟩ := hS
  let d := fun i ↦ h i - t * g i
  have hd (i : I) : d i < 0 := sub_neg.mpr ((hh i).trans (mul_pos ht (hg i)))
  have hd' : Regular d := fun i ↦ (hd i).ne
  have hD : S.D t = diagonal d := by
    rw [State.D, hH, hG, ← diagonal_smul, diagonal_sub]
    rfl
  let x := a * h e / (t * z)
  let y := a * h e / (t * x)
  have hx : x ≠ 0 := div_ne_zero (mul_ne_zero ha.ne' (hh e).ne) (mul_ne_zero ht.ne' hz)
  have h₁ : x * z = a * h e / t := by unfold x; field_simp
  have h₂ : x * y = a * h e / t := by unfold y; field_simp
  have hneg := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ha (hh e)) ht
  have hr := add_pos (mul_pos (mul_pos (by norm_num : (0 : K) < 2) hb) (sub_pos.mpr ht')) ha
  obtain ⟨hl, hx', htmp⟩ := wing hP hh hd hb hc ha ht hz e
  obtain ⟨hr', hy', htmp'⟩ := wing hQ hh hd hb hb ha ht hx e
  have heq : S.left e t c a (Pi.single e z) = Pi.single e x := by
    rw [State.left, hH, hD, hx']
  have heq' : S.right e t c b a (Pi.single e z) = Pi.single e y := by
    rw [State.right, heq, hH, hD, diagonal_transpose, diagonal_transpose, hy']
  have htmpP : FrameTest (S.tmpP e t c b a (Pi.single e z)) := by
    rwa [State.tmpP, hH, hD]
  have htmpQ : FrameTest (S.tmpQ e t c b a (Pi.single e z)) := by
    rwa [State.tmpQ, heq, hH, hD, diagonal_transpose, diagonal_transpose]
  refine ⟨⟨⟨?_, ?_, htmpP.det, ?_, htmpQ.det, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  · rwa [hH, hD]
  · rwa [heq, hH, hD, diagonal_transpose, diagonal_transpose]
  · rw [hD, diagonal_transpose]
    exact (htmpP.next hd' hb.ne').det
  · rw [transpose_transpose, hD]
    exact (htmpQ.next hd' hc.ne').det
  · rw [hG]
    exact Regular.det (fun i ↦ (hg i).ne')
  · rw [hG, heq]
    exact diagRemainder hg hr (h₁.trans_lt hneg) e
  · rw [hG, diagonal_transpose, heq', heq]
    exact diagRemainder hg hr ((mul_comm y x).trans h₂ |>.trans_lt hneg) e
  · unfold Test
    simp only [State.advance, heq, heq', hG, hH, hD, diagonal_transpose, diagDrop]
    refine ⟨⟨_, ?_, rfl⟩, ⟨_, ?_, rfl⟩, htmpP.afterReset hd' hb.ne' hc.ne',
      htmpQ.afterReset hd' hc.ne' hc.ne'⟩
    · intro i
      by_cases hi : i = e
      · rw [hi, Function.update_self, one_mul, h₂]
        exact sub_pos.mpr (hneg.trans (hg e))
      simpa [hi] using hg i
    · intro i
      by_cases hi : i = e
      · rw [hi, Function.update_self, h₂, mul_div_cancel₀ _ ht.ne', ← one_sub_mul]
        exact mul_neg_of_pos_of_neg (sub_pos.mpr ha') (hh e)
      simpa [hi] using hh i


lemma throughout {S : State I K} {P : Plan I K} {m : ℕ}
    (hS : Test S) (hb : 0 < P.b) (hc : 0 < P.c) (ha : 0 < P.a) (ha' : P.a < 1)
    (ht : ∀ i < m, 0 < P.t i ∧ P.t i < 1)
    (hv : ∀ i < m, ∃ z ≠ 0, P.v i = Pi.single P.e z) :
    ∀ i < m, (P.run S i).Safe P.e (P.t i) P.c P.b P.a (P.v i) := by
  have one (i : ℕ) (hi : i < m) (h : Test (P.run S i)) :
      (P.run S i).Safe P.e (P.t i) P.c P.b P.a (P.v i) ∧ Test (P.run S (i + 1)) := by
    obtain ⟨z, hz, eq⟩ := hv i hi
    rw [Plan.run, eq]
    exact h.step hb hc ha ha' (ht i hi).1 (ht i hi).2 hz P.e
  intro i hi
  apply (one i hi ?_).1
  induction i with
  | zero => exact hS
  | succ i ih =>
    have h := Nat.lt_of_succ_lt hi
    exact (one i h (ih h)).2

end TensorFit.Witness
