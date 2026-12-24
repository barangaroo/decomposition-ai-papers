import Ed9Finite

/-! Complex sizes. Bounds are uniform in the choice of all square roots. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace OAI.NumberTheory.Beal.Cyclic.Nine

open Real Shape

variable {x b c : ℤ}

lemma norm2_mul (z : ℂ) : ‖2*z‖=2*‖z‖ := by rw [norm_mul]; norm_num

lemma of_sq_norm {a : ℝ} (ha : 0 ≤ a) {z : ℂ} (h : ‖z^2‖ ≤ a^2) : ‖z‖ ≤ a := by
  rw [norm_pow] at h
  nlinarith

lemma arch_up {X Y : ℂ} {t L : ℝ} (ht : 0 < t) (hl : 0 < L)
    (hx : ‖X‖ ≤ (L/2)^2*t) (hy : ‖Y‖ ≤ (L/2)^2*t) (hn : X ≠ 0) :
    arch X Y ≤ log L + (log t)/2 := by
  have bound {a : ℝ} (h : a ≤ (L/2)^2*t) : √a ≤ L/2*√t := by
    apply (sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    rwa [mul_pow,sq_sqrt ht.le]
  have a := bound hx
  have f := bound hy
  have pos : 0 < ‖X‖ := norm_pos_iff.mpr hn
  calc
    arch X Y ≤ log (L*√t) := log_le_log (by positivity) (by linarith)
    _ = _ := by rw [log_mul hl.ne' (by positivity),log_sqrt ht.le]

lemma Numbers.T (N : Numbers x b c) : 0 < (b.natAbs:ℝ) := by
  exact_mod_cast (Int.natAbs_pos.mpr N.hn)

lemma Numbers.norm_r (N : Numbers x b c) {r : ℂ} (hr : r^2=c) : ‖r‖ ≤ √(b.natAbs:ℝ) := by
  apply of_sq_norm (by positivity)
  rw [hr,sq_sqrt N.T.le]
  simpa using (Nat.cast_le (α:=ℝ)).mpr N.large

lemma Numbers.norm_x (N : Numbers x b c) (i : Bool) :
    ‖side (x:ℂ) i‖ ≤ 2*√(b.natAbs:ℝ) := by
  have e : (x:ℂ)^2 = c-b := by exact_mod_cast (show x^2=c-b by linear_combination N.eqn)
  apply of_sq_norm (by positivity)
  rw [side_pow,e,mul_pow,sq_sqrt N.T.le]
  refine (norm_sub_le _ _).trans ?_
  have h : (c.natAbs:ℝ) ≤ b.natAbs := by exact_mod_cast N.large
  rw [show ‖(c:ℂ)‖=(c.natAbs:ℝ) by simp,show ‖(b:ℂ)‖=(b.natAbs:ℝ) by simp]
  linarith [N.T]

lemma Numbers.norm_rx (N : Numbers x b c) {r : ℂ} (hr : r^2=c) (i : Bool) :
    ‖r + side (x:ℂ) i‖ ≤ 3*√(b.natAbs:ℝ) := by
  exact (norm_add_le _ _).trans (by linarith [N.norm_r hr,N.norm_x i])

lemma Numbers.five_arch (N : Numbers x b c) {r : Qbar} (hr : r^2=c)
    (σ : Qbar →+* ℂ) (i : Bool) :
    arch (σ (X5 r x i)) (σ (Y5 r i)) ≤ log 4 + H b / 4 := by
  have e : (σ r)^2 = c := by rw [←map_pow,hr,map_intCast]
  have g := (map_ne_zero σ).mpr ((N.first hr).x i)
  have t := N.T
  refine (arch_up (L:=4) (t:=√(b.natAbs:ℝ)) (by positivity) (by norm_num) ?_ ?_ g).trans ?_
  · rw [map_x5,map_intCast,X5]
    linarith [N.norm_rx e i,sqrt_nonneg (b.natAbs:ℝ)]
  · rw [map_y5,Y5,norm2_mul]
    linarith [N.norm_r e,sqrt_nonneg (b.natAbs:ℝ)]
  · rw [log_sqrt t.le,H]
    linarith

lemma Numbers.nine_arch (N : Numbers x b c) {r a : Qbar} (hr : r^2=c) (ha : a^2=r)
    {W : Bool → Qbar} (hw : Lifts (x:Qbar) r W)
    (σ : Qbar →+* ℂ) (i : Bool × Bool) :
    arch (σ (X9 a W i)) (σ (Y9 a W i)) ≤ log 5 + H b / 8 := by
  have e : (σ r)^2 = c := by rw [←map_pow,hr,map_intCast]
  have f : (σ a)^2=σ r := by rw [←map_pow,ha]
  have g := (map_ne_zero σ).mpr ((N.second hr ha hw).x i)
  have t := N.T
  have w := hw.map σ
  rw [map_intCast] at w
  have d := w.vsq (N.nr e) f i.1 i.2
  let S := √(√(b.natAbs:ℝ))
  have s : 0 ≤ S := sqrt_nonneg _
  have s' : S^2=√(b.natAbs:ℝ) := sq_sqrt (sqrt_nonneg _)
  have hA : ‖σ a‖ ≤ S := of_sq_norm s (by rw [f,s']; exact N.norm_r e)
  have hV : ‖Vcoord (σ a) (side (σ (W i.1)) i.2)‖ ≤ 3*S := by
    apply of_sq_norm (by positivity)
    rw [d,norm2_mul,mul_pow,s']
    linarith [N.norm_rx e i.1,sqrt_nonneg (b.natAbs:ℝ)]
  refine (arch_up (L:=5) (t:=S) (by unfold S; positivity) (by norm_num) ?_ ?_ g).trans ?_
  · rw [map_x9,X9,norm2_mul]
    linarith
  · rw [map_y9,Y9]
    refine (norm_add_le _ _).trans ?_
    rw [norm2_mul]
    linarith
  · unfold S H
    rw [log_sqrt (sqrt_nonneg _),log_sqrt t.le]
    linarith

end OAI.NumberTheory.Beal.Cyclic.Nine
