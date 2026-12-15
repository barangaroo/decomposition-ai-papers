module

public import SixHeight
import OAI.NumberTheory.Beal.Numerics

/-! # Three exponents for signed repunits
The input for this file is the relation a^n + 1 = (a+1)T, with the selected
divisor T full and prime to 6. No bound on the base from the literature is proved here.
-/
set_option autoImplicit false
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape

namespace SixOrbit
variable {a n T : ℕ}

lemma tiny (ha : 10000 ≤ a) (he : a^n + 1 = (a+1)*T) :
    (n:ℝ)*log a ≤ log T + log a + 0.001 := by
  have ta : (10000:ℝ) ≤ a := by exact_mod_cast ha
  have ap : (0:ℝ) < a := by linarith
  have lo : (a:ℝ)^n < ((a:ℝ)+1)*T := by
    exact_mod_cast (show a^n < (a+1)*T by omega)
  have tp : 0 < (T:ℝ) := pos_of_mul_pos_right ((pow_pos ap n).trans lo) (by linarith)
  have hs := log_le_log (pow_pos ap n) lo.le
  rw [log_pow,log_mul (by linarith) tp.ne'] at hs
  have hu := log_le_log (by linarith : 0 < (a:ℝ)+1)
    (show (a:ℝ)+1 ≤ 1.001*a by linarith)
  rw [log_mul (by norm_num) ap.ne'] at hu
  linarith only [hu,hs,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1.001)]

lemma base_log (ha : 10000 ≤ a) : 9.2 ≤ log (a:ℝ) :=
  (show 9.2 ≤ log (10000:ℝ) by beal_num).trans
    (log_le_log (by norm_num) (by exact_mod_cast ha))

set_option maxHeartbeats 1000000 in
public theorem long (ha : 10000 ≤ a) (hn : 11 ≤ n) (ht : 0 < T)
    (hs : ¬2 ∣ T ∧ ¬3 ∣ T) (he : a^n + 1 = (a+1)*T) (hf : Full 3 T) : False := by
  have pr : Profile 3 4 0.4 := by
    refine ⟨by decide,by norm_num,?_⟩
    simp only [score,weightLog,Nat.cast_ofNat]
    beal_num
  have hnn : (11:ℝ) ≤ n := by exact_mod_cast hn
  have hc : 0.001 + hex.delta + max 0 (log 6 + budget 4) + log 2 + log 3/2 < 3.03 := by
    simp only [delta,e,budget]
    beal_num
  have hb := compare pr ha (by omega : 5 ≤ n) (by norm_num : (0:ℝ) ≤ 0)
    (by linarith) ht hs (by rw [he]; exact dvd_mul_left _ _) hf
  have hl := base_log ha
  have hnl := mul_le_mul_of_nonneg_right hnn (by linarith : 0 ≤ log (a:ℝ))
  linarith only [hb,hc,hl,hnl,tiny ha he]

set_option maxHeartbeats 1000000 in
public theorem seven (ha : 10000 ≤ a) (ht : 0 < T) (hs : ¬2 ∣ T ∧ ¬3 ∣ T)
    (he : a^7 + 1 = (a+1)*T) (hf : Full 5 T) : False := by
  have pr : Profile 5 (7/2) 0.444 := by
    refine ⟨by decide,by norm_num,?_⟩
    simp only [score,weightLog,Nat.cast_ofNat]
    beal_num
  have hc : 0.001 + hex.delta + max 0 (log 6 + budget (7/2)) + log 2 + log 3/2 < 2.94 := by
    simp only [delta,e,budget]
    beal_num
  have hb := compare pr ha (by decide : 5 ≤ 7) (by norm_num : (0:ℝ) ≤ 0)
    (by norm_num) ht hs (by rw [he]; exact dvd_mul_left _ _) hf
  have hlo := tiny ha he
  norm_num only [Nat.cast_ofNat] at hb hlo
  linarith only [hb,hc,base_log ha,hlo]

set_option maxHeartbeats 1000000 in
public theorem five (ha : 10000 ≤ a) (ht : 0 < T) (hs : ¬2 ∣ T ∧ ¬3 ∣ T)
    (he : a^5 + 1 = (a+1)*T) (hf : Full 100 T) : log (T:ℝ) < 260 := by
  have pr : Profile 100 (13/4) 0.47 := by
    refine ⟨by decide,by norm_num,?_⟩
    simp only [score,weightLog,Nat.cast_ofNat]
    beal_num
  have hc : 0.001 + hex.delta + max 0 (log 6 + budget (13/4)) + log 2 + log 3/2 < 2.90 := by
    simp only [delta,e,budget]
    beal_num
  have hb := compare pr ha (by decide : 5 ≤ 5) (by norm_num : (0:ℝ) ≤ 1/6)
    (by norm_num) ht hs (by rw [he]; exact dvd_mul_left _ _) hf
  have hlo := tiny ha he
  norm_num only [Nat.cast_ofNat] at hb hlo
  linarith only [hb,hc,hlo]

public theorem at_five {y q : ℕ} (ha : 10000 ≤ a) (hy : 11 ≤ y)
    (hs : ¬2 ∣ y^q ∧ ¬3 ∣ y^q) (he : a^5 + 1 = (a+1)*y^q) : q < 127 := by
  by_contra! hq
  have hp : 0 < y := by omega
  have h := five ha (pow_pos hp q) hs he ((Full.pow hp q).mono (by omega))
  rw [Nat.cast_pow,log_pow] at h
  have hl : 2.3 ≤ log (y:ℝ) :=
    (show 2.3 ≤ log (11:ℝ) by beal_num).trans (log_le_log (by norm_num) (by exact_mod_cast hy))
  have hb := mul_le_mul (show (127:ℝ) ≤ q by exact_mod_cast hq) hl (by norm_num)
    (Nat.cast_nonneg _)
  linarith

end SixOrbit
#print axioms SixOrbit.long
#print axioms SixOrbit.seven
#print axioms SixOrbit.five
#print axioms SixOrbit.at_five
