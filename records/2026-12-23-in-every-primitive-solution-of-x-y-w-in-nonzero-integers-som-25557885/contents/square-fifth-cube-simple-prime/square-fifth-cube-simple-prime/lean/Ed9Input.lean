import Ed9Orbit
import OAI.NumberTheory.Beal.PrimitiveSum

/-! Signed data. The larger odd power is b. No power assumption is needed
until we use Full to apply a local packet at every prime. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace OAI.NumberTheory.Beal.Cyclic.Nine

open Real Shape

structure Numbers (x b c : ℤ) : Prop where
  eqn : x^2+b=c
  hn : b ≠ 0
  cn : c ≠ 0
  large : c.natAbs ≤ b.natAbs
  cop : b.natAbs.Coprime c.natAbs

def ord (m : ℤ) (p : Nat.Primes) : ℝ := m.natAbs.factorization p.val

def H (b : ℤ) : ℝ := log (b.natAbs : ℝ)

lemma full_at {m : ℤ} {k : ℕ} (h : Full k m.natAbs) (p : Nat.Primes) :
    ord m p = 0 ∨ k ≤ ord m p := by
  unfold ord
  by_cases hd : p.val ∣ m.natAbs
  · right; exact_mod_cast h _ p.property hd
  · left; rw [Nat.factorization_eq_zero_of_not_dvd hd,Nat.cast_zero]

lemma int_at {m : ℤ} (h : m ≠ 0) (p : Nat.Primes) :
    JExact (m : PadicAlgCl p.val) (ord m p) (ord m p-1) := by
  rw [ord, Nat.factorization_def _ p.property]
  exact JExact.intCast h

variable {x b c : ℤ} {K T : Type*} [Field K] [Field T]

lemma Numbers.local_data (N : Numbers x b c) (p : Nat.Primes) {r : PadicAlgCl p.val}
    (hr : r^2=c) :
    Data p (x:PadicAlgCl p.val) b c r (ord b p) (ord c p) := by
  refine ⟨by exact_mod_cast N.eqn,hr,JBound.intCast x,JBound.intCast b,JBound.intCast c,
    int_at N.hn p,int_at N.cn p,?_⟩
  by_cases h : p.val ∣ b.natAbs
  · have f : ¬p.val ∣ c.natAbs := fun g =>
      p.property.not_dvd_one (N.cop.gcd_eq_one ▸ Nat.dvd_gcd h g)
    right; rw [ord,Nat.factorization_eq_zero_of_not_dvd f,Nat.cast_zero]
  · left; rw [ord,Nat.factorization_eq_zero_of_not_dvd h,Nat.cast_zero]

@[simp] lemma two_map (σ : K →+* T) : σ 2 = 2 := by rw [←one_add_one_eq_two, map_add, map_one, one_add_one_eq_two]

lemma mid_map (σ : K →+* T) (r x : K) :
    σ (mid r x) = mid (σ r) (σ x) := by simp [mid]

lemma mob_map (σ : K →+* T) (w : K) : σ (mob w) = mob (σ w) := by simp [mob]

lemma mid_conj (r z : K) : mid (-r) z = mid r (-z) := by
  simp only [mid,mul_neg,div_neg_eq_neg_div,←neg_div]
  congr 1
  ring

lemma Numbers.nr [CharZero K] (N : Numbers x b c) {r : K} (hr : r^2=c) : r ≠ 0 := by
  have h : (c:K) ≠ 0 := by exact_mod_cast N.cn
  rw [←hr] at h
  exact fun e => h (by rw [e]; norm_num)

lemma Numbers.no_sq [CharZero K] (N : Numbers x b c) {r : K} (hr : r^2=c) (i : Bool) :
    r^2 ≠ (side (x:K) i)^2 := by
  rw [hr,side_pow]
  have e : (x:K)^2+b=c := by exact_mod_cast N.eqn
  have h : (b:K) ≠ 0 := by exact_mod_cast N.hn
  exact fun f => h (by linear_combination e + f)

def X5 (r x : K) (i : Bool) := r + side x i
def Y5 (r : K) (_i : Bool) := 2*r

lemma Numbers.first (N : Numbers x b c) {r : Qbar} (hr : r^2=c) :
    Orbit (X5 r x) (Y5 r) := by
  have h := N.nr hr
  constructor
  · intro i e
    have f : r = -side (x:Qbar) i := eq_neg_of_add_eq_zero_left e
    exact N.no_sq hr i (by rw [f,neg_sq])
  · intro i
    exact mul_ne_zero (by norm_num) h
  · intro i e
    unfold X5 Y5 at e
    have f : r = side (x:Qbar) i := by linear_combination -e
    exact N.no_sq hr i (by rw [f])
  · intro σ i
    change ∃ j, σ (mid r (side (x:Qbar) i)) = mid r (side (x:Qbar) j)
    rw [mid_map,side_map,map_intCast]
    have e : (σ r)^2 = r^2 := by rw [←map_pow,hr,map_intCast]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with a|a
    · exact ⟨i,by rw [a]⟩
    · refine ⟨!i,?_⟩
      rw [a,mid_conj]
      cases i <;> simp

lemma Numbers.mid_ok (N : Numbers x b c) {r : Qbar} (hr : r^2=c) (i : Bool) :
    mid r (side (x:Qbar) i) ≠ 0 ∧ mid r (side (x:Qbar) i) ≠ 1 := by
  have f := N.first hr
  exact ⟨div_ne_zero (f.x i) (f.y i),fun h => f.xy i ((div_eq_one_iff_eq (f.y i)).mp h)⟩

end OAI.NumberTheory.Beal.Cyclic.Nine
