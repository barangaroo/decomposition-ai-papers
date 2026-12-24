import HxNear

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace OAI.NumberTheory.Beal.Cyclic.Nine.Simple

open Real Shape

variable {p : Nat.Primes} {t u x b r c : PadicAlgCl p.val} {m v : ℝ}

def cost5 (p : Nat.Primes) (a : ℝ) := 0.3716/2*a - 4/3*ram p - 0.501*tri p

lemma near5 (hm : 5 ≤ m) (s : t+u=1) (f : Far p u m 1) :
    Both p (35/8) (-t/u) (cost5 p m) := by
  have z : u ≠ 0 := f.val.ne
  have ht : -t/u-1 = -u⁻¹ := by
    rw [show t=1-u by linear_combination s]
    field_simp
    ring
  have d := f.inv_loss.neg.bound
  rw [←ht] at d
  have E := places p
  let M := m/2-ram p
  let C := M-2/3*ram p-5/2*tri p
  have h : JBound (-t/u-1) (ram p+M) (ram p+M-1) :=
    d.mono (by dsimp [M]; linarith) (by dsimp [M]; linarith)
  apply (active rate5 h (c:=C) ?_ ?_ ?_ ?_).mono
  · unfold C M cost5
    linarith
  all_goals dsimp [C,M]; linarith

lemma unit5 (s : t+u=1) (a : Far p t 0 0) (b : Far p u 0 0) :
    Both p (35/8) (-t/u) (cost5 p 0) := by
  have e := places p
  have h := a.neg.div_loss b
  rw [sub_self] at h
  have h' : JExact (-t/u) 0 (0-0) := by
    rcases ram01 p with d|d
    · simpa [d] using h
    have vn : u ≠ 0 := b.val.ne
    have ht : -t/u = 1-u⁻¹ := by
      rw [show t=1-u by linear_combination s]
      field_simp
      ring
    rw [ht]
    have v := JExact.one.sub_of_lt b.inv_loss.bound (by linarith)
    exact v.mono (le_min (by norm_num) (by linarith))
  unfold cost5
  exact quiet h' (by norm_num) (by linarith) (by linarith [abs_nonneg (0:ℝ)])

lemma pole5 (hv : 6 ≤ v) (s : t+u=1)
    (h : JExact t (v-2*ram p) (v-2*ram p-1) ∨ JExact u (v-2*ram p) (v-2*ram p-1)) :
    Both p (35/8) (-t/u) (cost5 p 0) := by
  have e := places p
  have aux {z w : PadicAlgCl p.val} (hs : z+w=1)
      (hz : JExact z (v-2*ram p) (v-2*ram p-1)) : JExact w 0 (0-1) := by
    have d := hz.neg
    rw [show -z=w-1 by linear_combination -hs] at d
    exact (unit_of_diff d (by linarith)).mono (by norm_num)
  unfold cost5
  rcases h with d|d
  · refine quiet (d.neg.div_loss (aux s d)) (by norm_num) (by linarith) ?_
    linarith [le_abs_self (v-2*ram p-0)]
  · refine quiet ((aux ((add_comm u t).trans s) d).neg.div_loss d) (by norm_num) (by linarith) ?_
    linarith [neg_le_abs (0-(v-2*ram p))]

lemma packet5 (F : Data p x b c r v m) (hm : m=0 ∨ 5 ≤ m) (hv : v=0 ∨ 6 ≤ v) :
    Both p (35/8) ((x+r)/(x-r)) (cost5 p m) := by
  have eq : (x+r)/(x-r) = -mid r x/mid r (-x) := by
    unfold mid
    rw [neg_div',div_div_div_cancel_right₀ (mul_ne_zero two_ne_zero F.nr)]
    rw [show r+ -x= -(x-r) by ring,neg_div_neg_eq,add_comm r x]
  rw [eq]
  have s := mid_sum r x F.nr
  rcases hm with h|h
  · rw [h]
    rcases hv with g|g
    · subst m v
      exact unit5 s (F.flat rfl rfl) (F.neg.flat rfl rfl)
    · exact pole5 g s (F.near (by linarith))
  · exact near5 h s (F.neg.pole (by linarith))

end OAI.NumberTheory.Beal.Cyclic.Nine.Simple
