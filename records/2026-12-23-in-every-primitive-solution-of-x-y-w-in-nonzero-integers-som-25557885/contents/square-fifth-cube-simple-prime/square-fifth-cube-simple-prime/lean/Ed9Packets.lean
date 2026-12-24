import Ed9Data

/-! Total gains, before dividing by the number of ratios. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace OAI.NumberTheory.Beal.Cyclic.Nine

open Real Shape

variable {p : Nat.Primes} {x b c r t u : PadicAlgCl p.val} {m v : ℝ}

lemma near5sum (hm : 5 ≤ m) (s : t+u=1)
    (h : JExact t (m-2*ram p) (m-2*ram p-1)) :
    ∃ a b, Both p t a ∧ Both p u b ∧ 0.567*m-8*ram p ≤ a+b := by
  have E := (ram_bounds p).1
  have d := h.neg
  rw [show -t=u-1 by linear_combination -s] at d
  exact ⟨_,_,small5 hm h,active5 hm d,by linarith⟩

lemma near9sum (hm : 9 ≤ m) (s : t+u=1)
    (h : JExact t (m-2*ram p) (m-2*ram p-1)) :
    ∃ a b, Twin p t a ∧ Twin p u b ∧ 0.595*m-9*ram p ≤ a+b := by
  have E := (ram_bounds p).1
  have d := h.neg
  rw [show -t=u-1 by linear_combination -s] at d
  exact ⟨_,_,small9 hm h,active9 hm d,by linarith⟩

lemma Data.packet5 (F : Data p x b c r m v) (hm : m=0 ∨ 5 ≤ m) (hv : v=0 ∨ 9 ≤ v) :
    ∃ a b, Both p (mid r x) a ∧ Both p (mid r (-x)) b ∧ 0.567*m-8*ram p ≤ a+b := by
  rcases hm with h|h
  · have each : ∀ z : PadicAlgCl p.val, Data p z b c r m v → Both p (mid r z) (-4*ram p) := by
      intro z G
      rcases hv with a|a
      · exact far5 (G.flat h a) le_rfl (by linarith)
      · exact far5 (G.pole (by linarith)) (by norm_num) (by linarith)
    exact ⟨_,_,each _ F,each _ F.neg,by linarith⟩
  · have s := mid_sum r x F.nr
    rcases F.near h with a|a
    · exact near5sum h s a
    rw [add_comm] at s
    obtain ⟨_,_,d,e,f⟩ := near5sum h s a
    exact ⟨_,_,e,d,by linarith⟩

lemma Data.packet9 (F : Data p x b c r m v) (hm : m=0 ∨ 9 ≤ m) (hv : v=0 ∨ 5 ≤ v) :
    ∃ a b, Twin p (mid r x) a ∧ Twin p (mid r (-x)) b ∧ 0.595*m-9*ram p ≤ a+b := by
  have s := mid_sum r x F.nr
  rcases hm with h|h
  · have each : ∀ z : PadicAlgCl p.val, Data p z b c r m v → Twin p (mid r z) (-(9/2)*ram p) := by
      intro z G
      have e := mid_sum r z G.nr
      rcases hv with a|a
      · exact far9 (G.flat h a) (G.neg.flat h a) e le_rfl (by linarith)
      · exact far9 (G.pole (by linarith)) (G.neg.pole (by linarith)) e (by norm_num) (by linarith)
    exact ⟨_,_,each _ F,each _ F.neg,by linarith⟩
  · rcases F.near (by linarith) with a|a
    · exact near9sum h s a
    rw [add_comm] at s
    obtain ⟨_,_,d,e,f⟩ := near9sum h s a
    exact ⟨_,_,e,d,by linarith⟩

end OAI.NumberTheory.Beal.Cyclic.Nine
