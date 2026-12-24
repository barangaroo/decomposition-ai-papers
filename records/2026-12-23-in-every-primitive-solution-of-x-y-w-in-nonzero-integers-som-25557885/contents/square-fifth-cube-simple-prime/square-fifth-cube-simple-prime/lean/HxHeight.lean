import HxArch

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace OAI.NumberTheory.Beal.Cyclic.Nine.Simple

open Real Shape

set_option exponentiation.threshold 500

lemma budget5 :
    log (14/5) + hex.delta + max 0 (log 6 + budget (35/8)) +
      (4/3)*log 2 + 0.501*log 3 + (0.3716/2)*log 512 <
      (0.3716/2 - 1/6) * (420 * log 2) := by
  simp only [delta,e,budget]
  beal_num

lemma budget6 :
    log (5/2) + hex.delta + max 0 (log 12 + budget 4) + (4/3)*log 2 + 0.501*log 3 <
      (0.4003/4 - 1/12) * (420 * log 2) := by
  simp only [delta,e,budget]
  beal_num

variable {x b c : ℤ}

lemma lower {t : ℕ} (h : 2^420 ≤ t) : 420*log 2 ≤ log (t:ℝ) := by
  have e : (2:ℝ)^420 ≤ (t:ℝ) := by exact_mod_cast h
  have w := log_le_log (by positivity) e
  rw [log_pow] at w
  push_cast at w
  exact w

/-- If the 5-full term is at least 1/512 of the maximum, compare at that term. -/
lemma major5 (N : Equation x b c) (fb : Full 6 b.natAbs) (fc : Full 5 c.natAbs)
    {t : ℕ} (hb : b.natAbs ≤ t) (hc : c.natAbs ≤ t)
    (major : t ≤ 512*c.natAbs) : t < 2^420 := by
  by_contra! h
  have big := lower h
  have hs : 9+log 2 ≤ log (14/5) + log (t:ℝ)/6 := by
    have A : 9+log 2 ≤ log (14/5) + (420*log 2)/6 := by beal_num
    linarith
  have ht : 0 < (t:ℝ) := by exact_mod_cast lt_of_lt_of_le (Int.natAbs_pos.mpr N.hn) hb
  have nc : 0 < (c.natAbs:ℝ) := by exact_mod_cast Int.natAbs_pos.mpr N.cn
  have maj : log (t:ℝ) ≤ log 512 + H c := by
    rw [H,←log_mul (by norm_num) nc.ne']
    exact log_le_log ht (by exact_mod_cast major)
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (c:Qbar) (show 0<2 by decide)
  have e := orbit_bound compare (first N hr) 0 (q:=35/8) (by norm_num) (paid c (0.3716/2))
    hs (arch5 N hr ht (by exact_mod_cast hb) (by exact_mod_cast hc)) (five_fin N fb fc hr)
  simp only [Fintype.card_unit,Nat.cast_one,mul_one] at e
  linarith only [e,budget5,big,maj]

lemma minor5 (N : Numbers x b c) (fb : Full 6 b.natAbs) (fc : Full 5 c.natAbs)
    (minor : 512*c.natAbs ≤ b.natAbs) : b.natAbs < 2^420 := by
  by_contra! h
  have big : 420*log 2 ≤ H b := lower h
  have hs : 9+log 2 ≤ log (5/2) + H b/12 := by
    have A : 9+log 2 ≤ log (5/2) + (420*log 2)/12 := by beal_num
    linarith
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (c:Qbar) (show 0<2 by decide)
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq r (show 0<2 by decide)
  choose W hw using fun i => IsAlgClosed.exists_pow_nat_eq (mid r (side (x:Qbar) i)) (show 0<2 by decide)
  have e := orbit_bound compare (second N hr ha (W:=W) hw) (1/2) (q:=4) (by norm_num)
    (paid b (0.4003/4)) hs (arch6 N (by exact_mod_cast minor) hr ha hw) (six_fin N fb fc hr ha hw)
  rw [Fintype.card_bool,Nat.cast_ofNat,show (6:ℝ)*2=12 by norm_num] at e
  linarith only [e,budget6,big]

/-- Joint height cutoff. The first comparison also handles comparable sizes in the other order. -/
theorem height56 (eqn : x^2+c+b=0) (hc : c ≠ 0) (hb : b ≠ 0)
    (cop : c.natAbs.Coprime b.natAbs) (fc : Full 5 c.natAbs) (fb : Full 6 b.natAbs) :
    max c.natAbs b.natAbs < 2^420 := by
  have N : Equation x b (-c) :=
    ⟨by linear_combination eqn,hb,neg_ne_zero.mpr hc,by simpa using cop.symm⟩
  rcases le_total b.natAbs (512*c.natAbs) with h|h
  · exact major5 N fb (by simpa) (le_max_right ..) (by simp)
      (by rw [Int.natAbs_neg]; omega)
  · rw [max_eq_right (by omega)]
    exact minor5 (c:=-c) ⟨N.eqn,hb,N.cn,by rw [Int.natAbs_neg]; omega,N.cop⟩ fb (by simpa) (by simpa)

#print axioms height56

end OAI.NumberTheory.Beal.Cyclic.Nine.Simple
