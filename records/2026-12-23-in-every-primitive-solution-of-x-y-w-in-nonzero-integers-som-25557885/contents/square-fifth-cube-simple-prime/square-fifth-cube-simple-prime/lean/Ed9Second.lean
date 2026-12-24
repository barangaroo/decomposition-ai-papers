import Ed9Input

/-! The second map uses both signs twice. Its denominator is nonzero
because the intermediate root can never be -1. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace OAI.NumberTheory.Beal.Cyclic.Nine

open Real Shape

variable {K T : Type*} [Field K] [Field T] {x b c : ℤ}

def Vcoord (a w : K) := 2*a*w
def X9 (a : K) (W : Bool → K) (i : Bool × Bool) := 2*Vcoord a (side (W i.1) i.2)
def Y9 (a : K) (W : Bool → K) (i : Bool × Bool) := 2*a+Vcoord a (side (W i.1) i.2)

def Lifts (x r : K) (W : Bool → K) : Prop :=
  ∀ i, (W i)^2 = mid r (side x i)

lemma Lifts.map (σ : K →+* T) {x r : K} {W : Bool → K} (hw : Lifts x r W) :
    Lifts (σ x) (σ r) (fun i => σ (W i)) := by
  intro i
  rw [←map_pow,hw i,mid_map,side_map]

lemma Vcoord_sq [CharZero K] {a r x w : K} (hr : r ≠ 0) (ha : a^2=r)
    (h : w^2 = mid r x) : (Vcoord a w)^2 = 2*(r+x) := by
  unfold Vcoord
  rw [mul_pow,mul_pow,ha,h,mid]
  field_simp

lemma Lifts.vsq [CharZero K] {x a r : K} {W : Bool → K} (hw : Lifts x r W)
    (hr : r ≠ 0) (ha : a^2=r) (i j : Bool) :
    (Vcoord a (side (W i) j))^2 = 2*(r+side x i) :=
  Vcoord_sq hr ha (by rw [side_pow,hw i])

lemma xy9 [CharZero K] {a : K} (h : a ≠ 0) (W : Bool → K) (i j : Bool) :
    X9 a W (i,j) / Y9 a W (i,j) = mob (side (W i) j) := by
  let w := side (W i) j
  change 2*(2*a*w)/(2*a+2*a*w) = 2*w/(w+1)
  rw [show 2*a+2*a*w=(w+1)*(2*a) by ring,show 2*(2*a*w)=2*w*(2*a) by ring]
  exact mul_div_mul_right _ _ (mul_ne_zero (by norm_num) h)

lemma Numbers.second (N : Numbers x b c) {r a : Qbar} (hr : r^2=c) (ha : a^2=r)
    {W : Bool → Qbar} (hw : Lifts (x:Qbar) r W) : Orbit (X9 a W) (Y9 a W) := by
  have h : a ≠ 0 := fun e => N.nr hr (by rw [←ha,e]; norm_num)
  have d := mul_ne_zero (show (2:Qbar) ≠ 0 by norm_num) h
  have ok (i j : Bool) :
      (side (W i) j)^2 ≠ 0 ∧ (side (W i) j)^2 ≠ 1 := by
    rw [side_pow,hw i]
    exact N.mid_ok hr i
  constructor
  · rintro ⟨i,j⟩
    have g : side (W i) j ≠ 0 := fun e => (ok i j).1 (by rw [e]; norm_num)
    exact mul_ne_zero (by norm_num) (mul_ne_zero d g)
  · rintro ⟨i,j⟩ e
    change 2*a + 2*a*side (W i) j = 0 at e
    have f : 2*a*(side (W i) j + 1) = 0 := by linear_combination e
    have u := (mul_eq_zero.mp f).resolve_left d
    exact (ok i j).2 (by rw [eq_neg_of_add_eq_zero_left u]; norm_num)
  · rintro ⟨i,j⟩ e
    change 2*(2*a*side (W i) j) = 2*a+2*a*side (W i) j at e
    have f : 2*a*(side (W i) j - 1) = 0 := by linear_combination e
    have u := sub_eq_zero.mp ((mul_eq_zero.mp f).resolve_left d)
    exact (ok i j).2 (by rw [u]; norm_num)
  · rintro σ ⟨i,j⟩
    obtain ⟨l,hl⟩ := (N.first hr).stable σ i
    have e : (σ (side (W i) j))^2 = (W l)^2 := by
      rw [←map_pow,side_pow,hw i,hw l]
      exact hl
    obtain ⟨k,hk⟩ := side_all e
    exact ⟨(l,k),by rw [xy9 h,xy9 h,mob_map,hk]⟩

end OAI.NumberTheory.Beal.Cyclic.Nine
