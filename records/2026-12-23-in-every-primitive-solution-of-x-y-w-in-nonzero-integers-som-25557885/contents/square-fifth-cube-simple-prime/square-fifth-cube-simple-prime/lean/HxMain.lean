import HxHeight
import HxCert

/-! A simple prime divisor of the cube base in a primitive square plus fifth power. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace OAI.NumberTheory.Beal.Cyclic.Nine.Simple

open Real Shape
set_option exponentiation.threshold 500

theorem cube_full {a : ℕ} (f : Full 2 a) : Full 6 (a^3) := by
  intro p hp hd
  have k := f p hp (hp.dvd_of_dvd_pow hd)
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  omega

theorem noFull {x y w : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hw : w ≠ 0)
    (g : y.gcd w = 1) (e : x^2 + y^5 + w^3 = 0) (f : Full 2 w.natAbs) : False := by
  have co : y.natAbs.Coprime w.natAbs := g
  have hb := height56 e (pow_ne_zero _ hy) (pow_ne_zero _ hw)
    (by rw [Int.natAbs_pow,Int.natAbs_pow]; exact (co.pow_left 5).pow_right 3)
    (by rw [Int.natAbs_pow]; exact Full.pow (Int.natAbs_pos.mpr hy) 5)
    (by rw [Int.natAbs_pow]; exact cube_full f)
  rw [Int.natAbs_pow,Int.natAbs_pow] at hb
  exact Edwards.Simple.finite2 hx hy hw g e hb f

/-- Prime-order obstruction on the cube base. All signs and units are allowed. -/
theorem thin235 {x y w : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hw : w ≠ 0)
    (g : y.gcd w = 1) (e : x^2 + y^5 = w^3) :
    ∃ p : ℕ, p.Prime ∧ p ∣ w.natAbs ∧ ¬ p^2 ∣ w.natAbs := by
  by_contra h
  refine noFull hx hy (neg_ne_zero.mpr hw) ?_ ?_ ?_
  · change Nat.gcd y.natAbs (-w).natAbs = 1
    rw [Int.natAbs_neg]
    exact g
  · rw [e]; ring
  · rw [Int.natAbs_neg]
    intro p hp hd
    by_contra u
    exact h ⟨p,hp,hd,fun t => u ((hp.pow_dvd_iff_le_factorization
      (Int.natAbs_pos.mpr hw).ne').mp t)⟩

/-- Each exponent k=3t for t≥2, including even k, and both signs. -/
theorem noScaled {x y z : ℤ} {t : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (g : y.gcd z = 1) (ht : 2 ≤ t)
    (e : x^2 + y^5 = z^(3*t) ∨ x^2 + y^5 + z^(3*t) = 0) : False := by
  have co : y.natAbs.Coprime z.natAbs := g
  have H := (Full.pow (Int.natAbs_pos.mpr hz) t).mono ht
  rw [mul_comm 3 t,pow_mul] at e
  rcases e with h|h
  · refine noFull hx hy (neg_ne_zero.mpr (pow_ne_zero t hz)) ?_ ?_ ?_
    · change y.natAbs.Coprime (-(z^t)).natAbs
      rw [Int.natAbs_neg,Int.natAbs_pow]
      exact co.pow_right t
    · rw [h]; ring
    · rwa [Int.natAbs_neg,Int.natAbs_pow]
  · refine noFull hx hy (pow_ne_zero t hz) ?_ h ?_
    · change y.natAbs.Coprime (z^t).natAbs
      rw [Int.natAbs_pow]
      exact co.pow_right t
    · rwa [Int.natAbs_pow]

#print axioms noFull
#print axioms thin235
#print axioms noScaled
end OAI.NumberTheory.Beal.Cyclic.Nine.Simple
