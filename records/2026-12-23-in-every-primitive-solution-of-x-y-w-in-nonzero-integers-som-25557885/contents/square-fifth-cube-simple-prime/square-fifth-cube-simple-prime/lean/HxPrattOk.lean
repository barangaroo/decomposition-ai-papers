module

public import HxPratt
public import Mathlib.NumberTheory.LucasPrimality
public import OAI.NumberTheory.Beal.PrimitiveSum

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace OAI.NumberTheory.Beal.Edwards.Simple.Sift

variable {n a d p m k e : ℕ}

lemma block_step (d a : ℕ) : block (d+1) a = block d a * block d (a+2^d) := rfl

lemma block_dvd (lo : a ≤ p) (hi : p < a + 2^d) :
    p ∣ block d a := by
  induction d generalizing a with
  | zero =>
    rw [pow_zero] at hi
    change p ∣ a
    rw [show a=p by omega]
  | succ d ih =>
    rw [pow_succ] at hi
    rw [block_step]
    rcases lt_or_ge p (a+2^d) with l|l
    · exact dvd_mul_of_dvd_left (ih lo l) _
    · exact dvd_mul_of_dvd_right (ih l (by omega)) _

lemma trial_sound (hn : 2 ≤ n) (h : trial n d = true) : n.Prime := by
  simp only [trial,Bool.and_eq_true,Nat.ble_eq,beq_iff_eq] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨hn,?_⟩
  intro m hm hms hmn
  have hd : m < 2+2^d := by
    have g := (Nat.le_sqrt.mp hms).trans h.1
    rw [sq] at g
    have l : m ≤ 1+2^d := by
      by_contra! b
      exact g.not_gt (Nat.mul_self_lt_mul_self b)
    omega
  have dv := Nat.dvd_gcd hmn (block_dvd hm hd)
  rw [h.2] at dv
  have := Nat.eq_one_of_dvd_one dv
  omega

lemma tiny_ok (h : tiny n = true) : n.Prime := by
  simp only [tiny,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with (((rfl|rfl)|rfl)|rfl)|⟨hn,(h|h)|h⟩
  all_goals first | exact trial_sound hn h | decide

lemma window_mod (hp : 1<p) (he : e < 32^k) :
    window p a k e = a^e % p := by
  induction k generalizing e with
  | zero =>
    rw [pow_zero] at he
    have h : e=0 := by omega
    change 1=a^e % p
    rw [h,pow_zero,Nat.mod_eq_of_lt hp]
  | succ k ih =>
    rw [pow_succ] at he
    change ((window p a k (e/32))^32 * a^(e%32)) % p = a^e % p
    rw [ih ((Nat.div_lt_iff_lt_mul (by decide : 0<32)).mpr he)]
    have d : (a^(e/32))^32 * a^(e%32) = a^e := by
      rw [←pow_mul,←pow_add,Nat.mul_comm,add_comm,Nat.mod_add_div]
    exact (((Nat.mod_modEq _ p).pow 32).mul_right (a^(e%32))).trans (by rw [d])

lemma pow_test_eq (hp : 1<p) (h : p ≤ 2^140) (he : e < p) :
    powTest p a e = a^e % p := by
  exact window_mod hp (he.trans_le (h.trans (by decide)))

/-- Raising to the full exponent and testing each prime divisor of it. -/
def Covers (f : Cert) : Prop :=
  ∀ p a, 1 < p → p ≤ 2^140 → Cert.check p a f = true →
    ∀ q : ℕ, q.Prime → q ∣ f.val → (a : ZMod p)^((p-1)/q) ≠ 1

lemma checked_factor (hp : 1<p) (h : p ≤ 2^140) (he : e < p)
    (d : powTest p a e ≠ 1) : (a : ZMod p)^e ≠ 1 := by
  intro w
  rw [pow_test_eq hp h he] at d
  apply d
  rw [←ZMod.val_natCast, Nat.cast_pow,w,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hp]

lemma single {f : Cert} (hf : f.val.Prime)
    (test : ∀ p a, Cert.check p a f = (powTest p a ((p-1)/f.val) != 1)) :
    Covers f := by
  intro p a hp h t q hq hd
  rw [test,bne_iff_ne] at t
  rw [(Nat.prime_dvd_prime_iff_eq hq hf).mp hd]
  exact checked_factor hp h ((Nat.div_le_self ..).trans_lt (by omega)) t

lemma cert_big {p a : ℕ} {f : Cert}
    (h : (Cert.big p a f).valid = true) (hf : Covers f) : p.Prime := by
  simp only [Cert.valid,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨hp,hi⟩,fac⟩,ha⟩,test⟩,_⟩ := h
  apply lucas_primality p (a:ZMod p)
  · rw [pow_test_eq hp hi (by omega)] at ha
    have z := congrArg (fun n : ℕ => (n:ZMod p)) ha
    simpa only [ZMod.natCast_mod, Nat.cast_pow,Nat.cast_one] using z
  · intro q hq hd
    exact hf p a hp hi test q hq (by rwa [fac])

lemma covers_valid (f : Cert) (h : f.valid = true) : Covers f := by
  induction f with
  | small p =>
    apply single
    · exact tiny_ok h
    · intros; rfl
  | big p a f ih =>
    have g := (Bool.and_eq_true _ _).mp h
    exact single (cert_big h (ih g.2)) (by intros; rfl)
  | pair l r ihl ihr =>
    change (l.valid && r.valid) = true at h
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp h
    intro p a hp hi test q hq hd
    rw [Cert.check,Bool.and_eq_true] at test
    rw [Cert.val,hq.dvd_mul] at hd
    rcases hd with d|d
    · exact ihl u _ _ hp hi test.1 q hq d
    · exact ihr v _ _ hp hi test.2 q hq d

lemma prime_ok (f : Cert) (h : f.prime = true) : f.val.Prime := by
  cases f with
  | small p => exact tiny_ok h
  | big p a f =>
    change (Cert.big p a f).valid = true at h
    exact cert_big h (covers_valid f ((Bool.and_eq_true _ _).mp h).2)
  | pair l r => contradiction

lemma witness_ok (hn : 0 < n) (hf : Full 2 n) (f : Cert) : witness n f = false := by
  rw [Bool.eq_false_iff]
  intro h
  simp only [witness,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
  have hp := prime_ok f h.2
  exact h.1.2 (Nat.mod_eq_zero_of_dvd ((hp.pow_dvd_iff_le_factorization hn.ne').mpr
    (hf _ hp (Nat.dvd_of_mod_eq_zero h.1.1))))

end OAI.NumberTheory.Beal.Edwards.Simple.Sift
