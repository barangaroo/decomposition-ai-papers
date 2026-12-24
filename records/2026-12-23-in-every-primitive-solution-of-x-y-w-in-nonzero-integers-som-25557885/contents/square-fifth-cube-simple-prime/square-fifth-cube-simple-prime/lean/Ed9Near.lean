import Ed9Base

/-! Two packets carried by the two roots of 4 t(1−t)=B/C, when p divides B. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace OAI.NumberTheory.Beal.Cyclic.Nine

open Real Shape

def mob {K : Type*} [Field K] (w : K) : K := 2*w/(w+1)

def Twin (p : Nat.Primes) (t : PadicAlgCl p.val) (g : ℝ) : Prop :=
  ∀ w : PadicAlgCl p.val, w^2 = t →
    ∃ a b, Both p (mob w) a ∧ Both p (mob (-w)) b ∧ g ≤ a+b

variable {p : Nat.Primes} {t u w : PadicAlgCl p.val} {m h : ℝ}

lemma quiet_unit (ht : JExact t 0 0) : Both p t (-ram p) := by
  apply quiet (v:=0) (D:=0) (p:=p) (by simpa using ht) le_rfl le_rfl
  simp

lemma unit_of_diff (ht : JExact (t-1) h (h-1)) (hh : 1 ≤ h) :
    JExact t 0 0 := by
  have a := JExact.one.add_of_lt ht.bound (by linarith)
  rw [add_sub_cancel] at a
  exact a.mono (le_min le_rfl (by linarith))

lemma active5 (hm : 5 ≤ m)
    (ht : JExact (t-1) (m-2*ram p) (m-2*ram p-1)) :
    Both p t ((m-6*ram p)*0.567-ram p) := by
  have e := ram_bounds p
  by_cases h : 4*ram p ≤ m-2*ram p
  · apply (active five_rate ht h (by linarith) ?_).mono (by linarith)
    rcases ram01 p with f|f <;> simp only [f] at * <;> linarith
  · exact (quiet_unit (p:=p) (unit_of_diff ht (by linarith))).mono (by linarith)

lemma small5 (hm : 5 ≤ m)
    (ht : JExact t (m-2*ram p) (m-2*ram p-1)) :
    Both p t (-2*ram p) := by
  have e := ram_bounds p
  refine quiet ht (by norm_num) (by linarith) ?_
  linarith [le_abs_self (m-2*ram p)]

lemma mob_diff {K : Type*} [Field K] (z : K) (hz : z+1 ≠ 0) :
    mob z - 1 = (z-1)/(z+1) := by
  unfold mob
  field_simp
  ring

lemma mob_mate {K : Type*} [Field K] (z : K) (hz : z+1 ≠ 0) (hz' : z-1 ≠ 0) :
    mob (-z) = mob z / (mob z - 1) := by
  have hn : -z+1 ≠ 0 := by rw [show -z+1 = -(z-1) by ring]; exact neg_ne_zero.mpr hz'
  rw [mob_diff z hz]
  unfold mob
  field_simp
  ring

lemma active9Aux (hm : 9 ≤ m)
    (ht : JExact (w-1) (m-2*ram p-ram p) (m-2*ram p-ram p-1))
    (hu : JExact (w+1) (ram p) (ram p-1)) :
    Both p (mob w) ((m-8*ram p)*0.595+3/2*ram p) ∧ Both p (mob (-w)) (-ram p) := by
  have e := ram_bounds p
  have a : JExact (mob w - 1) (m-4*ram p) (m-4*ram p-1) := by
    rw [mob_diff w hu.val.ne,show m-4*ram p = m-2*ram p-ram p-ram p by ring]
    exact ht.div_loss hu
  constructor
  · apply (active nine_rate a (by linarith) (by linarith) ?_).mono (by linarith)
    rcases ram01 p with f|f <;> simp only [f] at * <;> linarith
  · have b := unit_of_diff a (by linarith)
    rw [mob_mate w hu.val.ne ht.val.ne]
    refine quiet ((b.mono (show (0:ℝ)-1 ≤ 0 by norm_num)).div_loss a)
      (by norm_num) (by linarith) ?_
    linarith [neg_le_abs (0-(m-4*ram p))]

lemma active9 (hm : 9 ≤ m)
    (ht : JExact (t-1) (m-2*ram p) (m-2*ram p-1)) :
    Twin p t ((m-8*ram p)*0.595+ram p/2) := by
  have e := ram_bounds p
  intro w hw
  rw [←hw] at ht
  rcases ht.peel_sq_one (two p) (by linarith) (by linarith) with ⟨a,b⟩|⟨a,b⟩
  · obtain ⟨c,d⟩ := active9Aux hm a b
    exact ⟨_,_,c,d,by linarith⟩
  · have a' := a.neg
    have b' := b.neg
    rw [show -(w+1) = -w-1 by ring] at a'
    rw [show -(w-1) = -w+1 by ring] at b'
    obtain ⟨c,d⟩ := active9Aux hm a' b'
    rw [neg_neg] at d
    exact ⟨_,_,d,c,by linarith⟩

lemma small9Aux (hm : 9 ≤ m)
    (hw : JExact w ((m-2*ram p)/2) ((m-2*ram p)/2-(1+ram p))) :
    Both p (mob w) (-2*ram p) := by
  have e := ram_bounds p
  have a : JExact (w+1) 0 (0-(1+ram p)) := by
    rw [add_comm]
    exact (JExact.one.add_of_lt hw.bound (by linarith)).mono (le_min (by linarith) (by linarith))
  have b := (jtwo p).mono (show ram p - (1+ram p) ≤ ram p-1 by linarith)
  refine quiet ((b.mul_loss hw).div_loss a) (by linarith) (by linarith) ?_
  linarith [le_abs_self (ram p + (m-2*ram p)/2-0)]

lemma small9 (hm : 9 ≤ m)
    (ht : JExact t (m-2*ram p) (m-2*ram p-1)) :
    Twin p t (-4*ram p) := by
  intro w hw
  have a := root hw ht
  exact ⟨_,_,small9Aux hm a,small9Aux hm a.neg,by linarith⟩

end OAI.NumberTheory.Beal.Cyclic.Nine
