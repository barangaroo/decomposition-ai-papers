import HxFinite

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace OAI.NumberTheory.Beal.Cyclic.Nine.Simple

open Real Shape

lemma up {X Y : ℂ} {t L : ℝ} (ht : 0 < t) (hl : 0 < L)
    (hx : ‖X‖ ≤ (L/2)^3*t) (hy : ‖Y‖ ≤ (L/2)^3*t) (hn : X ≠ 0) :
    arch X Y ≤ log L + (log t)/3 := by
  have bound (a : ℝ) (ha : 0 ≤ a) (h : a ≤ (L/2)^3*t) :
      a^((1:ℝ)/3) ≤ L/2*t^((1:ℝ)/3) := by
    refine (rpow_le_rpow ha h (by norm_num : (0:ℝ) ≤ 1/3)).trans ?_
    have d : ((L/2)^3)^((1:ℝ)/3) = L/2 := by
      simpa only [Nat.cast_ofNat, one_div] using
        pow_rpow_inv_natCast (x:=L/2) (n:=3) (by positivity) (by norm_num)
    rw [mul_rpow (by positivity) ht.le,d]
  have l := bound _ (norm_nonneg _) hx
  have u := bound _ (norm_nonneg _) hy
  have pos : 0 < ‖X‖ := norm_pos_iff.mpr hn
  calc
    arch X Y ≤ log (L*t^((1:ℝ)/3)) := log_le_log (by positivity) (by linarith)
    _ = _ := by rw [log_mul hl.ne' (by positivity),log_rpow ht]; ring

variable {x b c : ℤ}

lemma arch5 (N : Equation x b c) {r : Qbar} (hr : r^2=c)
    {t : ℝ} (ht : 0 < t) (hb : (b.natAbs:ℝ) ≤ t) (hc : (c.natAbs:ℝ) ≤ t)
    (σ : Qbar →+* ℂ) (i : Unit) :
    arch (σ (X r x i)) (σ (Y r x i)) ≤ log (14/5) + log t/6 := by
  have g := (map_ne_zero σ).mpr ((first N hr).x i)
  have e : (σ r)^2 = c := by rw [←map_pow,hr,map_intCast]
  have h : ‖σ r‖ ≤ √t := by
    apply of_sq_norm (sqrt_nonneg _)
    rw [e,sq_sqrt ht.le]
    simpa using hc
  have j : ‖(x:ℂ)‖ ≤ 3/2*√t := by
    have a : (x:ℂ)^2 = c-b := by exact_mod_cast (show x^2=c-b by linear_combination N.eqn)
    apply of_sq_norm (by positivity)
    rw [a,mul_pow,sq_sqrt ht.le]
    refine (norm_sub_le _ _).trans ?_
    rw [show ‖(c:ℂ)‖=(c.natAbs:ℝ) by simp,show ‖(b:ℂ)‖=(b.natAbs:ℝ) by simp]
    linarith
  refine (up (L:=14/5) (t:=√t) (by positivity) (by norm_num) ?_ ?_ g).trans ?_
  · rw [X,map_add,map_intCast]
    exact (norm_add_le _ _).trans (by linarith [sqrt_nonneg t])
  · rw [Y,map_sub,map_intCast]
    exact (norm_sub_le _ _).trans (by linarith [sqrt_nonneg t])
  · rw [log_sqrt ht.le]; linarith

lemma arch6 (N : Numbers x b c) (small : 512*(c.natAbs:ℝ) ≤ b.natAbs)
    {r a : Qbar} (hr : r^2=c) (ha : a^2=r) {W : Bool → Qbar} (hw : Lifts (x:Qbar) r W)
    (σ : Qbar →+* ℂ) (i : Bool) :
    arch (σ (U a W i)) (σ (V a W i)) ≤ log (5/2) + H b / 12 := by
  have e : (σ r)^2 = c := by rw [←map_pow,hr,map_intCast]
  have f : (σ a)^2=σ r := by rw [←map_pow,ha]
  have g := (map_ne_zero σ).mpr ((second N hr ha hw).x i)
  have t := N.T
  let S := √(√(b.natAbs:ℝ))
  have s : 0 ≤ S := sqrt_nonneg _
  have s' : S^2=√(b.natAbs:ℝ) := sq_sqrt (sqrt_nonneg _)
  have hR : ‖σ r‖ ≤ 0.045*√(b.natAbs:ℝ) := by
    apply of_sq_norm (by positivity)
    rw [e,mul_pow,sq_sqrt t.le,show ‖(c:ℂ)‖=(c.natAbs:ℝ) by simp]
    linarith
  have hX : ‖side (x:ℂ) i‖ ≤ 1.01*√(b.natAbs:ℝ) := by
    have j : (x:ℂ)^2 = c-b := by exact_mod_cast (show x^2=c-b by linear_combination N.eqn)
    apply of_sq_norm (by positivity)
    rw [side_pow,j,mul_pow,sq_sqrt t.le]
    refine (norm_sub_le _ _).trans ?_
    rw [show ‖(c:ℂ)‖=(c.natAbs:ℝ) by simp,show ‖(b:ℂ)‖=(b.natAbs:ℝ) by simp]
    linarith
  have hA : ‖σ a‖ ≤ 0.22*S := by
    apply of_sq_norm (by positivity)
    rw [f,mul_pow,s']
    linarith [sqrt_nonneg (b.natAbs:ℝ)]
  have w := hw.map σ
  rw [map_intCast] at w
  have d := w.vsq (N.nr e) f i true
  have hV : ‖Vcoord (σ a) (σ (W i))‖ ≤ 1.46*S := by
    apply of_sq_norm (by positivity)
    change (Vcoord (σ a) (σ (W i)))^2=_ at d
    rw [d,norm2_mul,mul_pow,s']
    linarith [norm_add_le (σ r) (side (x:ℂ) i),sqrt_nonneg (b.natAbs:ℝ)]
  refine (up (L:=5/2) (t:=S) (by unfold S; positivity) (by norm_num) ?_ ?_ g).trans ?_
  · rw [map_u,U]
    refine (norm_add_le _ _).trans ?_
    rw [norm2_mul]
    linarith
  · rw [map_v,V]
    refine (norm_sub_le _ _).trans ?_
    rw [norm2_mul]
    linarith
  · unfold S H
    rw [log_sqrt (sqrt_nonneg _),log_sqrt t.le]
    linarith

end OAI.NumberTheory.Beal.Cyclic.Nine.Simple
