import Ed9Arch
import OAI.NumberTheory.Beal.SpectralBound.Inequality
import OAI.NumberTheory.Beal.Cyclic.LocalEstimate
import OAI.NumberTheory.Beal.Cyclic.Bridge

/-! Effective uniform height with minimum prime multiplicities. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace OAI.NumberTheory.Beal.Cyclic.Nine

open Real Shape
set_option exponentiation.threshold 400

lemma compare : Global Shape.Local :=
  global_of_spectral @Spectral.inequality localBridge

lemma gains (b : ℤ) (u v : ℝ) :
    HasPrimeSum (fun p => u * ord b p - v * ram p) (u * H b - v * log 2) :=
  ((HasPrimeSum.factorization b.natAbs).const_mul u).sub (HasPrimeSum.two.const_mul v)

lemma H_lower {b : ℤ} (h : 2^360 ≤ b.natAbs) : 360*log 2 ≤ H b := by
  have e : (2:ℝ)^360 ≤ (b.natAbs:ℝ) := by exact_mod_cast h
  have w := log_le_log (by positivity) e
  rw [log_pow] at w
  push_cast at w
  exact w

variable {x b c : ℤ}

theorem Numbers.height5 (N : Numbers x b c) (fb : Full 5 b.natAbs) (fc : Full 9 c.natAbs) :
    b.natAbs < 2^360 := by
  by_contra! h
  have big := H_lower h
  have hs : 9+log 2 ≤ log 4 + H b/4 := by
    have A : 9+log 2 ≤ log 4 + (360*log 2)/4 := by beal_num
    linarith
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (c:Qbar) (show 0<2 by decide)
  have e := orbit_bound compare (N.first hr) (gains b (0.567/2) 4)
    hs (N.five_arch hr) (N.five_fin fb fc hr)
  rw [Fintype.card_bool,Nat.cast_ofNat,show (4:ℝ)*2=8 by norm_num] at e
  linarith only [e,five_budget,big]

theorem Numbers.height9 (N : Numbers x b c) (fb : Full 9 b.natAbs) (fc : Full 5 c.natAbs) :
    b.natAbs < 2^360 := by
  by_contra! h
  have big := H_lower h
  have hs : 9+log 2 ≤ log 5 + H b/8 := by
    have A : 9+log 2 ≤ log 5 + (360*log 2)/8 := by beal_num
    linarith
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (c:Qbar) (show 0<2 by decide)
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq r (show 0<2 by decide)
  choose W hw using fun i => IsAlgClosed.exists_pow_nat_eq (mid r (side (x:Qbar) i)) (show 0<2 by decide)
  have e := orbit_bound compare (N.second hr ha (W:=W) hw) (gains b (0.595/4) (9/4))
    hs (N.nine_arch hr ha hw) (N.nine_fin fb fc hr ha hw)
  rw [Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat,
    show (4:ℝ)*(2*2)=16 by norm_num] at e
  linarith only [e,nine_budget,big]

/-- All signs, without requiring a global exponent for either summand. -/
theorem height59 (eqn : x^2+b+c=0) (hb : b ≠ 0) (hc : c ≠ 0)
    (cop : b.natAbs.Coprime c.natAbs) (fb : Full 5 b.natAbs) (fc : Full 9 c.natAbs) :
    max b.natAbs c.natAbs < 2^360 := by
  rcases le_total c.natAbs b.natAbs with h|h
  · have N : Numbers x b (-c) :=
      ⟨by linear_combination eqn,hb,neg_ne_zero.mpr hc,by simpa,by simpa⟩
    rw [max_eq_left h]
    exact N.height5 fb (by simpa)
  · have N : Numbers x c (-b) :=
      ⟨by linear_combination eqn,hc,neg_ne_zero.mpr hb,by simpa,by simpa using cop.symm⟩
    rw [max_eq_right h]
    exact N.height9 fc (by simpa)

#print axioms height59
end OAI.NumberTheory.Beal.Cyclic.Nine
