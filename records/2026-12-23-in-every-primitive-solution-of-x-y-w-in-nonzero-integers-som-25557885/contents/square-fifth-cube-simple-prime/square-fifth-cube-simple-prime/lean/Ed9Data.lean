import Ed9Far

/-! Local hypotheses shared by the two maps. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace OAI.NumberTheory.Beal.Cyclic.Nine

open Real Shape

def mid {K : Type*} [Field K] (r x : K) := (r+x)/(2*r)

lemma mid_norm {K : Type*} [Field K] (r x : K) (hr : r ≠ 0) :
    mid r x = (x/r+1)/2 := by
  unfold mid
  rw [mul_comm (2:K),←div_div,add_div,div_self hr,add_comm]

lemma mid_sum {K : Type*} [Field K] [CharZero K] (r x : K) (hr : r ≠ 0) :
    mid r x + mid r (-x) = 1 := by
  rw [mid_norm r x hr, mid_norm r (-x) hr, neg_div]
  ring

structure Data (p : Nat.Primes) (x b c r : PadicAlgCl p.val) (m v : ℝ) : Prop where
  sum : x^2+b=c
  sq : r^2=c
  x0 : JBound x 0 0
  b0 : JBound b 0 0
  c0 : JBound c 0 0
  bm : JExact b m (m-1)
  cv : JExact c v (v-1)
  cop : m=0 ∨ v=0

variable {p : Nat.Primes} {x b c r : PadicAlgCl p.val} {m v : ℝ}

namespace Data

variable (F : Data p x b c r m v)
include F

lemma neg : Data p (-x) b c r m v :=
  ⟨by simpa using F.sum,F.sq,F.x0.neg,F.b0,F.c0,F.bm,F.cv,F.cop⟩

lemma nr : r ≠ 0 := by
  have h := F.cv.val.ne
  rw [←F.sq] at h
  exact fun e => h (by rw [e]; norm_num)

lemma rel : (x/r)^2 - 1 = -(b/c) := by
  rw [div_pow,F.sq,div_sub_one F.cv.val.ne, show x^2-c= -b by linear_combination F.sum,neg_div]

lemma xu (h : 0 < v) : JExact x 0 0 := by
  have a := F.bm.val
  rw [F.cop.resolve_right h.ne'] at a
  have hbc := a.sub_of_lt F.cv.val.bound h
  rw [show b - c = -(x^2) by linear_combination F.sum] at hbc
  have s := hbc.neg
  rw [neg_neg] at s
  have w := s.of_pow (by decide)
  rw [zero_div] at w
  exact F.x0.exact w

lemma near (h : 5 ≤ m) :
    JExact (mid r x) (m-2*ram p) (m-2*ram p-1) ∨
    JExact (mid r (-x)) (m-2*ram p) (m-2*ram p-1) := by
  have e := ram_bounds p
  have a : JExact ((x/r)^2-1) m (m-1) := by
    rw [F.rel]
    have z := F.bm.div_loss F.cv
    rw [F.cop.resolve_left (by linarith),sub_zero] at z
    exact z.neg
  rw [mid_norm r x F.nr,mid_norm r (-x) F.nr,neg_div,
    show m-2*ram p=m-ram p-ram p by ring]
  rcases a.peel_sq_one (two p) (by linarith) (by linarith) with ⟨l,_⟩|⟨l,_⟩
  · right
    rw [show -(x/r)+1 = -(x/r-1) by ring]
    exact l.neg.div_loss (jtwo p)
  · exact Or.inl (l.div_loss (jtwo p))

lemma flat (hm : m=0) (hv : v=0) : Far p (mid r x) v 0 := by
  have E := (ram_bounds p).1
  have H := F.cv.val
  have B := F.bm.val
  rw [hv] at H
  rw [hm] at B
  have q : JExact r 0 (0-ram p) := by
    have a := root F.sq ((F.c0.exact H).mono (show (0:ℝ)-0 ≤ 0 by norm_num))
    simpa using a
  have j : JBound (x/r) 0 (0-ram p) := by
    simpa using (F.x0.mono le_rfl (show (0:ℝ)-ram p ≤ 0 by linarith)).div_loss q
  have i := (JExact.one (p:=p.val)).bound.mono le_rfl (show (0:ℝ)-ram p ≤ 0 by linarith)
  have h := j.add i
  have u : VExact p.val ((x/r+1)*(x/r-1)) 0 := by
    rw [show (x/r+1)*(x/r-1)=(x/r)^2-1 by ring,F.rel]
    simpa using (B.div H).neg
  have w := h.exact (unit_left h.val (j.sub i).val u)
  have a := w.div_loss ((two_clean p).mono (show ram p - ram p ≤ 0 by linarith))
  rw [mid_norm r x F.nr,hv]
  simpa only [Far,neg_zero,zero_div,zero_add] using a

lemma pole (hv : 0 < v) : Far p (mid r x) v 1 := by
  have E := (ram_bounds p).1
  have j := root F.sq F.cv
  have w := ((F.xu hv).mono (show (0:ℝ)-(1+ram p) ≤ 0 by linarith)).div_loss j
  have a := w.add_of_lt JExact.one.bound (by linarith)
  have h := a.mono (show 0-v/2-(1+ram p) ≤ min _ 0 by exact le_min le_rfl (by linarith))
  rw [mid_norm r x F.nr]
  have d := h.div_loss ((jtwo p).mono (show ram p - (1+ram p) ≤ ram p-1 by linarith))
  simpa only [Far,zero_sub,neg_div] using d

end Data

end OAI.NumberTheory.Beal.Cyclic.Nine
