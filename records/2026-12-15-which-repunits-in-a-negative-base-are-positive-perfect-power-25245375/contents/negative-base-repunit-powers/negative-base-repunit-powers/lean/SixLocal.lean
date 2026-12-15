module

public import OAI.NumberTheory.Beal.Cyclic.DegreeTwelveBound
import OAI.NumberTheory.Beal.Numerics

/-!
# Measuring a divisor of a power plus one at all six flags

For a root u of u² = -a^n, the marks u and -u contribute at complementary flags.
The hexagon machinery and jet lemmas come from OpenAI, openai/math at d8a83e95f278.
This argument permits a selected full divisor and an explicit cost at n = 5.
-/

set_option autoImplicit false
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Shape
open DegreeTwelve (e₂ e₃ fee es vd_hex wild_hex val_two)

namespace SixOrbit
noncomputable section
variable {a n T k : ℕ} {R Q μ : ℝ} {p : Nat.Primes}
    {u : PadicAlgCl p.val}

public structure Profile (k : ℕ) (Q R : ℝ) : Prop where
  three : 3 ≤ k
  size : 1 < Q
  sum : 2 * R ≤ score Q (hex.weightLog true) 1 (1-1/k) +
    score Q (hex.weightLog false) 1 (1-1/k)

@[expose] public def cost (a : ℕ) (μ : ℝ) (p : Nat.Primes) :=
  fee p + μ * a.factorization p.val

lemma sign_gain {m : ℝ} (b : Bool) (hk : 3 ≤ k)
    (h3 : e₃ p = 0) (hm : (k:ℝ) ≤ m) (hu : JBound (u - ε b) m (m-1)) :
    hex.Local p Q u (m * score Q (hex.weightLog b) 1 (1-1/k)) := by
  have k3 : (3:ℝ) ≤ k := by exact_mod_cast hk
  have kp : (0:ℝ) < k := by linarith
  have kle : 1 / (k:ℝ) ≤ 1 := by rw [div_le_iff₀ kp]; linarith
  have mle : 1 ≤ m * (1 / (k:ℝ)) := by
    rw [← mul_div_assoc, mul_one, le_div_iff₀ kp]; linarith
  have hdep : hex.depth p.val b m = m := by
    cases b <;> simp [depth, vf, vd_hex, wild_hex, h3]
  refine Local.scaled b m (1-1/k) _ hu ?_ (by linarith)
    (by linarith) (by simp) hdep.ge ?_ le_rfl ?_
  · rw [vd_hex, wild_hex, h3]; linarith
  · rw [hdep, mul_sub]; linarith
  · cases b <;> simp [vf, vd_hex,h3]

lemma both_active {m : ℝ} (pr : Profile k Q R) (h3 : e₃ p = 0)
    (hm : (k:ℝ) ≤ m) (hu : JBound (u-1) m (m-1)) :
    ∃ r s, hex.Local p Q u r ∧ hex.Local p Q (-u) s ∧ 2 * (R*m) ≤ r+s := by
  have hv : JBound (-u - ε false) m (m-1) := by
    rw [show -u - ε false = -(u-1) by simp [ε]; ring]
    exact hu.neg
  refine ⟨_,_,sign_gain true pr.three h3 hm hu, sign_gain false pr.three h3 hm hv,?_⟩
  have hh := mul_le_mul_of_nonneg_left pr.sum ((Nat.cast_nonneg _).trans hm)
  linarith

lemma measured (pr : Profile k Q R) (hu : u^2 = -(a^n:ℕ))
    (ht : 0 < T) (hs : ¬2 ∣ T ∧ ¬3 ∣ T) (hdt : T ∣ a^n+1)
    (hf : Full k T) (hp : p.val ∣ T) :
    ∃ r s, hex.Local p Q u r ∧ hex.Local p Q (-u) s ∧
      2 * (R * T.factorization p.val) ≤ r+s := by
  have h2 : e₂ p = 0 := ite_eq_right (by intro e; rw [e] at hp; exact hs.1 hp)
  have h3 : e₃ p = 0 := ite_eq_right (by intro e; rw [e] at hp; exact hs.2 hp)
  have hk : (k:ℝ) ≤ T.factorization p.val := by exact_mod_cast hf _ p.property hp
  have hle : (T.factorization p.val:ℝ) ≤ (a^n+1).factorization p.val := by
    exact_mod_cast ((Nat.factorization_le_iff_dvd ht.ne' (by omega)).mpr hdt) p.val
  let m : ℝ := (a^n+1).factorization p.val
  have m3 : (3:ℝ) ≤ m := (show (3:ℝ) ≤ k by exact_mod_cast pr.three).trans (hk.trans hle)
  have hx : JExact (u^2-1) m (m-1) := by
    rw [hu, show (-(a^n:ℕ):PadicAlgCl p.val)-1 = -((a^n+1:ℕ) : PadicAlgCl p.val) by
      push_cast; ring]
    dsimp [m]
    rw [Nat.factorization_def _ p.property]
    exact (JExact.natCast (by omega)).neg
  rcases hx.peel_sq_one (val_two p) (by linarith) (by linarith) with h|h
  · apply both_active pr h3 hk
    exact h.1.bound.mono (by linarith) (by linarith)
  · have hh : JBound (-u-1) (T.factorization p.val) ((T.factorization p.val:ℝ)-1) := by
      rw [show -u-1 = -(u+1) by ring]
      exact h.1.neg.bound.mono (by linarith) (by linarith)
    obtain ⟨r,s,hr,hs',hg⟩ := both_active pr h3 hk hh
    rw [neg_neg] at hs'
    exact ⟨s,r,hs',hr,by linarith⟩

lemma off_gain {r d : ℝ} (h : JExact u r (r-d))
    (hd : 0 ≤ d) (hμ : 0 ≤ μ) (hl : d ≤ e₂ p + |r|/3 + μ*a.factorization p.val) :
    hex.Local p Q u (-cost a μ p) := by
  apply Local.inactive h hd
  rw [cost, fee, vd_hex, wild_hex, show (hex.n:ℝ)=3 by norm_num [n]]
  have hnn := mul_nonneg hμ (Nat.cast_nonneg (a.factorization p.val))
  exact le_min (by linarith [es p]) (by linarith)

lemma unmeasured (ha : 0 < a) (hμ : 0 ≤ μ) (hn : 1 ≤ (n:ℝ)/6+μ)
    (hu : u^2 = -(a^n:ℕ)) : hex.Local p Q u (-cost a μ p) := by
  have h2 : VExact p.val ((2:ℕ) : PadicAlgCl p.val) (e₂ p) := by
    rw [Nat.cast_ofNat]; exact val_two p
  have hx : JExact (u^2) ((a^n).factorization p.val)
      (((a^n).factorization p.val:ℝ)-1) := by
    rw [hu, Nat.factorization_def _ p.property]
    exact (JExact.natCast (pow_pos ha n).ne').neg
  by_cases hp : p.val ∣ a
  · have hm : (1:ℝ) ≤ a.factorization p.val :=
      by exact_mod_cast p.property.factorization_pos_of_dvd ha.ne' hp
    have he := hx.of_pow h2
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, Nat.cast_mul, Nat.cast_ofNat,
      sub_sub] at he
    apply off_gain he (by linarith [es p]) hμ
    rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)*a.factorization p.val / 2)]
    have hle := mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (a.factorization p.val))
    linarith
  · have hz : (a^n).factorization p.val = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun h ↦ hp (p.property.dvd_of_dvd_pow h))
    rw [hz,Nat.cast_zero] at hx
    have hx' : JExact (u^2) 0 (0-0) := by
      rw [sub_zero, hu] at *
      exact (JBound.natCast _).neg.exact hx.val
    have he := hx'.of_pow h2
    rw [sub_sub] at he
    apply off_gain he (by linarith [es p]) hμ
    have hnn := mul_nonneg hμ (Nat.cast_nonneg (a.factorization p.val))
    linarith [abs_nonneg ((0:ℝ) / (2:ℕ))]

public theorem together (pr : Profile k Q R) (ha : 0 < a) (hμ : 0 ≤ μ)
    (hn : 1 ≤ (n:ℝ)/6+μ) (hu : u^2 = -(a^n:ℕ)) (ht : 0 < T)
    (hs : ¬2 ∣ T ∧ ¬3 ∣ T) (hdt : T ∣ a^n+1) (hf : Full k T) :
    ∃ r s, hex.Local p Q u r ∧ hex.Local p Q (-u) s ∧
      2 * (R * T.factorization p.val - cost a μ p) ≤ r+s := by
  by_cases hp : p.val ∣ T
  · obtain ⟨r,s,hr,hs',hle⟩ := measured pr hu ht hs hdt hf hp
    have hn' : 0 ≤ cost a μ p := by
      rw [cost,fee]
      have h := es p
      linarith [mul_nonneg hμ (Nat.cast_nonneg (a.factorization p.val))]
    exact ⟨r,s,hr,hs',by linarith⟩
  · rw [Nat.factorization_eq_zero_of_not_dvd hp, Nat.cast_zero, mul_zero]
    exact ⟨_,_,unmeasured ha hμ hn hu,unmeasured ha hμ hn ((neg_sq _).trans hu),by linarith⟩

end
end SixOrbit
#print axioms SixOrbit.together
