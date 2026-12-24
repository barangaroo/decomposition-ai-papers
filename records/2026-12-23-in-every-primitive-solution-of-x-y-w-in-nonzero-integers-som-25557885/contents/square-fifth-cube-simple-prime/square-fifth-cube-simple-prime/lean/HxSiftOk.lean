module

public import HxSift
public import HxPrattOk

/-! Soundness of Sift.cut. A failed test does not exclude a candidate. -/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace OAI.NumberTheory.Beal.Edwards.Simple.Sift

variable {n a d k p : ℕ}

lemma block_coprime (ha : 2 ≤ a) (h : a + 2^d ≤ n.minFac) :
    n.gcd (block d a) = 1 := by
  change n.Coprime (block d a)
  induction d generalizing a with
  | zero =>
    change n.Coprime a
    exact Nat.coprime_of_lt_minFac (by omega) (by simpa using h)
  | succ d ih =>
    rw [pow_succ] at h
    rw [block_step]
    exact (ih ha (by omega)).mul_right (ih (by omega) (by omega))

lemma block_factor (hp : p.Prime) (hd : p ∣ n) (lo : a ≤ p) (hi : p < a + 2^d) :
    n.gcd (block d a) ≠ 1 := by
  intro e
  exact hp.not_dvd_one (e ▸ Nat.dvd_gcd hd (block_dvd lo hi))

lemma first_correct (hm : n.minFac.Prime) (h : n.minFac^2 ∣ n)
    (ha : 2 ≤ a) (lo : a ≤ n.minFac) (hi : n.minFac < a+2^d) :
    thin n d a = false := by
  induction d generalizing a with
  | zero =>
    change (n % a^2 != 0) = false
    rw [pow_zero] at hi
    rw [show a=n.minFac by omega,Nat.mod_eq_zero_of_dvd h]
    rfl
  | succ d ih =>
    change (bif n.gcd (block d a) == 1 then thin n d (a+2^d) else thin n d a) = false
    rw [pow_succ] at hi
    rcases lt_or_ge n.minFac (a+2^d) with l|l
    · have f := block_factor hm (Nat.minFac_dvd n) lo l
      simpa only [beq_eq_false_iff_ne.mpr f,Bool.cond_false] using ih ha lo l
    · have f := block_coprime ha l
      rw [f]
      exact ih (by omega) l (by omega)

lemma simple_ok (hn : 0 < n) (hf : Full 2 n) : simpleSmall n = false := by
  unfold simpleSmall
  by_cases e : n.gcd (block 10 2) = 1
  · simp [e]
  · have q := Nat.minFac_prime (n:=n) (by rintro rfl; simp at e)
    have g := (q.pow_dvd_iff_le_factorization hn.ne').mpr (hf _ q (Nat.minFac_dvd n))
    exact Bool.and_eq_false_iff.mpr (Or.inr
      (first_correct q g le_rfl q.two_le (lt_of_not_ge fun h => e (block_coprime le_rfl h))))

set_option exponentiation.threshold 500 in
theorem ok {z : ℕ} (hn : 0 < n) (ht : max (z^5) (n^3) ≤ 2^420) (hf : Full 2 n) :
    cut z n = false := by
  obtain ⟨a,b⟩ := max_le_iff.mp ht
  simp only [cut,Nat.ble_eq.mpr a,Nat.ble_eq.mpr b,simple_ok hn hf,witness_ok hn hf,
    Bool.not_true,Bool.false_or]

end OAI.NumberTheory.Beal.Edwards.Simple.Sift
