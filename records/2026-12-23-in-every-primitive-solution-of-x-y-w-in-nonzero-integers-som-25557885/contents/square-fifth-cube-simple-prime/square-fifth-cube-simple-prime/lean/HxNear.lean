import HxBase

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace OAI.NumberTheory.Beal.Cyclic.Nine.Simple

open Real Shape

variable {p : Nat.Primes} {t z : PadicAlgCl p.val} {cut rate q m c : ℝ}

lemma short (h : JBound (z^2-1) (ram p+m) (ram p+m-1))
    (hm : 0 < m) (hl : ‖z-1‖ ≤ ‖z+1‖) :
    JBound (z-1) m (m-1) := by
  have hn : VExact p.val ((2:ℕ) : PadicAlgCl p.val) (ram p) := by simpa using two p
  have near : VBound p.val (z-1) m := by
    apply (two p).cancel_left
    have hle : ‖(2:PadicAlgCl p.val)‖ ≤ ‖z+1‖ := by
      rw [show (2:PadicAlgCl p.val) = (z+1)-(z-1) by ring, sub_eq_add_neg]
      apply (IsUltrametricDist.norm_add_le_max _ _).trans
      rw [norm_neg, max_eq_left hl]
    apply h.val.of_norm_le
    rw [show z^2-1=(z+1)*(z-1) by ring,norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  simpa using h.peel_one hn (ram_bounds p).2 (by simpa using near) (by linarith)

lemma active_one (b : Bool) (a : Fee q cut rate)
    (hz : JBound (z - ε b) m (m-1))
    (hm : (3/2)*tri p < m) (hc : 0 ≤ c) (hi : c ≤ m-(3/2)*tri p)
    (hl : c*cut ≤ m-(3/2)*tri p-1) :
    hex.Local p q z (2*hex.vf p.val b+c*score q (hex.weightLog b) 1 cut) := by
  have hv : hex.vf p.val b ≤ tri p/2 := by
    cases b
    · change (0:ℝ) ≤ tri p/2
      linarith [places p]
    · exact le_rfl
  refine Local.scaled b c cut (score q (hex.weightLog b) 1 cut) hz ?_ hc a.1 a.2.1 ?_ ?_ le_rfl le_rfl
  · change tri p/2 < m - tri p
    linarith
  · change _ ≤ m - tri p + tri p/2 - 2*hex.vf p.val b
    linarith
  · change _ ≤ m - tri p + tri p/2 - 2*hex.vf p.val b - 1
    linarith

lemma active (a : Fee q cut rate) (ht : JBound (t-1) (ram p+m) (ram p+m-1))
    (hm : (3/2)*tri p < m) (hc : 0 ≤ c) (hi : c ≤ m-(3/2)*tri p)
    (hl : c*cut ≤ m-(3/2)*tri p-1) :
    Both p q t (c*rate+tri p/2) := by
  intro s hs
  rw [←hs] at ht
  have vf1 : hex.vf p.val true = tri p/2 := rfl
  have vf2 : hex.vf p.val false = 0 := rfl
  have hscores := mul_le_mul_of_nonneg_left a.2.2 hc
  have pos : 0 < m := by linarith [places p]
  rcases le_total ‖s-1‖ ‖s+1‖ with h|h
  · have e := short ht pos h
    refine ⟨_,_,active_one true a e hm hc hi hl,active_one false a ?_ hm hc hi hl,by linarith⟩
    simpa [ε,sub_eq_add_neg,add_comm] using e.neg
  · have e := short (z:=-s) (by rwa [neg_sq]) pos (by
      rw [show -s-1= -(s+1) by ring,show -s+1= -(s-1) by ring,norm_neg,norm_neg]
      exact h)
    refine ⟨_,_,active_one false a ?_ hm hc hi hl,active_one true a e hm hc hi hl,by linarith⟩
    simpa [ε,sub_eq_add_neg,add_comm] using e.neg

end OAI.NumberTheory.Beal.Cyclic.Nine.Simple
