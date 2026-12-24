import HxOrbit

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace OAI.NumberTheory.Beal.Cyclic.Nine.Simple

open Real Shape

structure Equation (x b c : ℤ) : Prop where
  eqn : x^2+b=c
  hn : b ≠ 0
  cn : c ≠ 0
  cop : b.natAbs.Coprime c.natAbs

variable {x b c : ℤ} {K T : Type*} [Field K] [Field T]

lemma Equation.local_data (N : Equation x b c) (p : Nat.Primes) {r : PadicAlgCl p.val}
    (hr : r^2=c) :
    Data p (x:PadicAlgCl p.val) b c r (ord b p) (ord c p) := by
  refine ⟨by exact_mod_cast N.eqn,hr,JBound.intCast x,JBound.intCast b,JBound.intCast c,
    int_at N.hn p,int_at N.cn p,?_⟩
  by_cases h : p.val ∣ b.natAbs
  · have f : ¬p.val ∣ c.natAbs := fun g =>
      p.property.not_dvd_one (N.cop.gcd_eq_one ▸ Nat.dvd_gcd h g)
    right; rw [ord,Nat.factorization_eq_zero_of_not_dvd f,Nat.cast_zero]
  · left; rw [ord,Nat.factorization_eq_zero_of_not_dvd h,Nat.cast_zero]

def X (r x : K) (_ : Unit) := x+r
def Y (r x : K) (_ : Unit) := x-r

lemma first (N : Equation x b c) {r : Qbar} (hr : r^2=c) :
    Family (X r x) (Y r x) := by
  have d : (x:Qbar)^2+b=c := by exact_mod_cast N.eqn
  have n : (c:Qbar) ≠ 0 := by exact_mod_cast N.cn
  have f : (b:Qbar) ≠ 0 := by exact_mod_cast N.hn
  have u : (x:Qbar)^2 ≠ r^2 := fun e => f (by linear_combination d - e - hr)
  constructor
  · intro i e
    have h : (x:Qbar)= -r := eq_neg_of_add_eq_zero_left e
    exact u (by rw [h,neg_sq])
  · intro i e
    have h : (x:Qbar)=r := sub_eq_zero.mp e
    exact u (by rw [h])
  · intro i e
    unfold X Y at e
    have h : r=0 := by linear_combination e / 2
    exact n (by rw [←hr,h]; norm_num)
  · intro σ i
    have e : (σ r)^2 = r^2 := by rw [←map_pow,hr,map_intCast]
    refine ⟨(),?_⟩
    simp only [X,Y,map_div₀,map_add,map_intCast,map_sub]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with a|a
    · exact .inl (by rw [a])
    · exact .inr (by rw [a,sub_neg_eq_add,inv_div,sub_eq_add_neg])

def U (a : K) (W : Bool → K) (i : Bool) := 2*a+Vcoord a (W i)
def V (a : K) (W : Bool → K) (i : Bool) := 2*a-Vcoord a (W i)

lemma uv [CharZero K] {a : K} (h : a ≠ 0) (W : Bool → K) (i : Bool) :
    U a W i / V a W i = cay (W i) := by
  unfold U V Vcoord cay
  rw [show 2*a+2*a*W i=(1+W i)*(2*a) by ring,show 2*a-2*a*W i=(1-W i)*(2*a) by ring]
  exact mul_div_mul_right _ _ (mul_ne_zero (by norm_num) h)

lemma second (N : Numbers x b c) {r a : Qbar} (hr : r^2=c) (ha : a^2=r)
    {W : Bool → Qbar} (hw : Lifts (x:Qbar) r W) : Family (U a W) (V a W) := by
  have h : a ≠ 0 := fun e => N.nr hr (by rw [←ha,e]; norm_num)
  have f := N.second hr ha hw
  constructor
  · intro i
    exact f.y (i,true)
  · intro i
    simpa [V,Y9,Vcoord,sub_eq_add_neg] using f.y (i,false)
  · intro i e
    apply f.x (i,true)
    unfold U V at e
    change 2*Vcoord a (W i) = 0
    linear_combination e
  · intro σ i
    obtain ⟨l,hl⟩ := (N.first hr).stable σ i
    have eq : (σ (W i))^2 = (W l)^2 := by rw [←map_pow,hw i,hw l]; exact hl
    refine ⟨l,?_⟩
    rw [uv h,uv h,cay,map_div₀,map_add,map_sub,map_one,cay]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with d|d
    · exact .inl (by rw [d])
    · exact .inr (by rw [d,sub_neg_eq_add,inv_div,sub_eq_add_neg])

end OAI.NumberTheory.Beal.Cyclic.Nine.Simple
