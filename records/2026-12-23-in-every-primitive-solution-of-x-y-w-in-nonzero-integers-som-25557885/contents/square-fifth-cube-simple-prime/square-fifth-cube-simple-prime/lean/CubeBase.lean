import HxMain

/-! Reader interface: the statements of the paper, with ordinary integer operations
and prime factorization. Theorem 1 is `CubeBase.simple`, Corollary 2 is `CubeBase.scaled`
and Theorem 3 is `CubeBase.cap`. -/

set_option autoImplicit false
set_option exponentiation.threshold 500
namespace CubeBase

/-- Theorem 1. -/
theorem simple (x y w : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) (hw : w ≠ 0)
    (cop : y.gcd w = 1) (eqn : x^2+y^5=w^3) :
    ∃ p : ℕ, p.Prime ∧ w.natAbs.factorization p = 1 := by
  obtain ⟨p,hp,hd,h3⟩ := OAI.NumberTheory.Beal.Cyclic.Nine.Simple.thin235 hx hy hw cop eqn
  have h0 := (Int.natAbs_pos.mpr hw).ne'
  have h := hp.factorization_pos_of_dvd h0 hd
  rw [hp.pow_dvd_iff_le_factorization h0] at h3
  exact ⟨p,hp,by omega⟩

/-- Corollary 2. -/
theorem scaled (x y z : ℤ) (t : ℕ) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (cop : y.gcd z = 1) (ht : 2 ≤ t) :
    x^2+y^5 ≠ z^(3*t) ∧ x^2+y^5 ≠ -z^(3*t) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact OAI.NumberTheory.Beal.Cyclic.Nine.Simple.noScaled hx hy hz cop ht (Or.inl h)
  · exact OAI.NumberTheory.Beal.Cyclic.Nine.Simple.noScaled hx hy hz cop ht
      (Or.inr (by rw [h]; ring))

/-- Theorem 3. -/
theorem cap (x b c : ℤ) (hb : b ≠ 0) (hc : c ≠ 0)
    (cop : b.gcd c = 1)
    (left : ∀ p : ℕ, p.Prime → p ∣ b.natAbs → 5 ≤ b.natAbs.factorization p)
    (right : ∀ p : ℕ, p.Prime → p ∣ c.natAbs → 6 ≤ c.natAbs.factorization p)
    (eqn : x^2+b+c=0) :
    b.natAbs < 2^420 ∧ c.natAbs < 2^420 :=
  max_lt_iff.mp (OAI.NumberTheory.Beal.Cyclic.Nine.Simple.height56 eqn hb hc cop left right)

#print axioms simple
#print axioms scaled
#print axioms cap
end CubeBase
