import HxNear

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace OAI.NumberTheory.Beal.Cyclic.Nine.Simple

open Real Shape

def cay {K : Type*} [Field K] (w : K) := (1+w)/(1-w)

variable {p : Nat.Primes} {w t u z : PadicAlgCl p.val} {m v k : ℝ}

lemma rise6 (hm : 6 ≤ m)
    (hw : JExact (w^2) (m-2*ram p) (m-2*ram p-1)) :
    Both p 4 (cay w) ((m/2-3*ram p)*0.4003 - 0.501*tri p) := by
  have h := root rfl hw
  have E := places p
  have a : JExact (1-w) 0 (0-(1+ram p)) :=
    (JExact.one.sub_of_lt h.bound (by linarith)).mono (le_min (by linarith) (by linarith))
  have b := (jtwo p).mono (show ram p - (1+ram p) ≤ ram p-1 by linarith)
  have d := ((b.mul_loss h).div_loss a).bound
  rw [show 2*w/(1-w) = cay w-1 by
    unfold cay
    rw [div_sub_one a.val.ne]; ring] at d
  let M := m/2-2*ram p
  let C := M-ram p-5/2*tri p
  have w1 : JBound (cay w-1) (ram p+M) (ram p+M-1) :=
    d.mono (by dsimp [M]; linarith) (by dsimp [M]; linarith)
  apply (active rate6 w1 (c:=C) ?_ ?_ ?_ ?_).mono
  · unfold C M
    linarith
  all_goals dsimp [C,M]; linarith

lemma drop6 (hm : 6 ≤ m)
    (hw : JExact (w^2-1) (m-2*ram p) (m-2*ram p-1)) :
    Both p 4 (cay w) (-(5/3)*ram p - 0.501*tri p) := by
  have E := places p
  unfold cay
  rw [add_comm, show 1-w= -(w-1) by ring]
  rcases hw.peel_sq_one (two p) (by linarith) (by linarith) with ⟨a,b⟩|⟨a,b⟩
  · refine quiet (b.div_loss a.neg) (by norm_num) (by linarith) ?_
    linarith [neg_le_abs (ram p-(m-2*ram p-ram p))]
  · refine quiet (a.div_loss b.neg) (by norm_num) (by linarith) ?_
    linarith [le_abs_self (m-2*ram p-ram p-ram p)]

lemma flat6 (hw : JExact w 0 0) (ht : VExact p.val (1-w^2) 0) :
    JExact (cay w) 0 0 := by
  have a := JExact.one.bound.add hw.bound
  have b := JExact.one.bound.sub hw.bound
  rw [show 1-w^2=(1+w)*(1-w) by ring] at ht
  have x := a.exact (unit_left a.val b.val ht)
  rw [mul_comm] at ht
  have y := b.exact (unit_left b.val a.val ht)
  simpa [cay] using x.div y

lemma large6 (hw : JExact w v (v-k)) (hn : v < 0) (hd : v+k ≤ 3/2*ram p) (hk : 0 ≤ k) :
    JExact (cay w) 0 (0-ram p/2) := by
  have e := places p
  have h := hw.sub_of_lt JExact.one.bound hn
  have d := h.mono (le_min le_rfl (by linarith))
  have eq : cay w = -1 - 2/(w-1) := by
    unfold cay
    rw [show 1-w= -(w-1) by ring]
    field_simp [h.val.ne]
    ring
  rw [eq]
  have j := (two_clean p).div d
  exact (JExact.one.neg.sub_of_lt j.bound (by linarith)).mono
    (le_min (by linarith) (le_min (by linarith) (by linarith)))

lemma far6 (a : Far p (w^2) v k) (b : Far p t v k) (s : w^2+t=1)
    (hk : 0 ≤ k) (hv : 5*k ≤ v) :
    Both p 4 (cay w) (-(3/2)*ram p - 0.501*tri p) := by
  have e := places p
  have h := root rfl a
  have J : JExact (cay w) 0 (0-ram p/2) := by
    rcases (show (-v/2-ram p)/2 ≤ 0 by linarith).eq_or_lt with f|f
    · have H : VExact p.val (1-w^2) 0 := by
        rw [show 1-w^2=t by linear_combination -s]
        have d : VExact p.val t (-v/2-ram p) := b.val
        rwa [show -v/2-ram p=0 by linarith] at d
      rw [f,show k+ram p+ram p=0 by linarith,sub_zero] at h
      exact (flat6 h H).mono (by linarith)
    · exact large6 h f (by linarith) (by linarith)
  refine quiet J (by linarith) (by linarith) ?_
  rw [abs_zero]
  linarith

end OAI.NumberTheory.Beal.Cyclic.Nine.Simple
