import Ed9Near

/-! Inactive packets when the numerator is a unit. The inverse coordinate
at infinity recovers enough jet precision to keep the cost at 2 below 9/4. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace OAI.NumberTheory.Beal.Cyclic.Nine

open Real Shape

variable {p : Nat.Primes} {x y w t u : PadicAlgCl p.val} {v k : ℝ}

lemma unit_left (hx : VBound p.val x 0) (hy : VBound p.val y 0)
    (he : VExact p.val (x*y) 0) : VExact p.val x 0 := by
  have hn := mul_ne_zero_iff.mp he.ne
  obtain ⟨a,ha⟩ := VExact.exists (p:=p.val) hn.1
  obtain ⟨b,hb⟩ := VExact.exists (p:=p.val) hn.2
  have e := (ha.mul hb).unique he
  rw [←show a=0 by linarith [ha.bound_iff.mp hx,hb.bound_iff.mp hy]]
  exact ha

lemma two_clean (p : Nat.Primes) : JExact (2 : PadicAlgCl p.val) (ram p) 0 := by
  have a := JBound.natCast (p:=p.val) 2
  rw [Nat.cast_ofNat] at a
  exact a.exact (two p)

lemma mob_unit (hw : JExact w 0 0) (ht : VExact p.val (1-w^2) 0) :
    JExact (mob w) (ram p) (ram p-3/2*ram p) := by
  have e := (ram_bounds p).1
  have hw1 := hw.bound.add JExact.one.bound
  have hw2 := JExact.one.bound.sub hw.bound
  rw [show 1-w^2=(w+1)*(1-w) by ring] at ht
  have d := hw1.exact (unit_left hw1.val hw2.val ht)
  have j := ((two_clean p).mul hw).div d
  rw [add_zero,sub_zero] at j
  exact j.mono (le_min (by linarith) (by rw [min_def]; split <;> linarith))

lemma mob_large (hw : JExact w v (v-k)) (hn : v < 0) (hd : v+k ≤ 3/2*ram p) :
    JExact (mob w) (ram p) (ram p-3/2*ram p) := by
  have e := (ram_bounds p).1
  have d := JExact.one.add_of_lt hw.inv.bound (by linarith)
  have f : mob w = 2/(1+w⁻¹) := by
    rw [show 1+w⁻¹ = (w+1)/w by field_simp [hw.val.ne]]
    unfold mob
    rw [div_div_eq_mul_div]
  rw [f]
  have j := (two_clean p).div d
  rw [sub_zero] at j
  refine j.mono (le_min ?_ (by linarith))
  rw [min_def]; split <;> linarith

lemma far9Aux (hw : JExact w v (v-k)) (hn : v ≤ 0)
    (hd : v+k ≤ 3/2*ram p)
    (h0 : v = 0 → k = 0 ∧ VExact p.val (1-w^2) 0) :
    Both p (mob w) (-(9/4)*ram p) := by
  have e := (ram_bounds p).1
  have j : JExact (mob w) (ram p) (ram p-3/2*ram p) := by
    rcases hn.eq_or_lt with h|h
    · obtain ⟨h',u⟩ := h0 h
      rw [h,h',sub_zero] at hw
      exact mob_unit hw u
    · exact mob_large hw h hd
  refine quiet j (by linarith) (by linarith) ?_
  rw [abs_of_nonneg e]
  linarith

/-- k tracks the jet loss on extracting a root of a nonunit integer. -/
def Far (p : Nat.Primes) (t : PadicAlgCl p.val) (v k : ℝ) : Prop :=
  JExact t (-v/2-ram p) (-v/2-ram p-(k+ram p))

lemma far5 (a : Far p t v k) (hk : 0 ≤ k) (hv : 9*k ≤ v) :
    Both p t (-4*ram p) := by
  have e := (ram_bounds p).1
  refine quiet a (by linarith) (by linarith) ?_
  linarith [neg_le_abs (-v/2-ram p)]

lemma far9 (a : Far p t v k) (b : Far p u v k) (s : t+u=1)
    (hk : 0 ≤ k) (hv : 5*k ≤ v) :
    Twin p t (-(9/2)*ram p) := by
  have e := (ram_bounds p).1
  intro w hw
  have A : ∀ z : PadicAlgCl p.val, z^2=t → Both p (mob z) (-(9/4)*ram p) := by
    intro z hz
    refine far9Aux (root hz a) (by linarith) (by linarith) ?_
    intro h
    refine ⟨by linarith,?_⟩
    rw [hz,show 1-t = u by linear_combination -s]
    have d : VExact p.val u (-v/2-ram p) := JExact.val b
    rwa [show -v/2-ram p=0 by linarith] at d
  exact ⟨_,_,A w hw,A (-w) (by simpa using hw),by linarith⟩

end OAI.NumberTheory.Beal.Cyclic.Nine
