module

public import Lengths

/-!
# Length seven without a height estimate for cubes

Three times the cube root lies strictly between two consecutive integers.
The final reduction uses only the stated large-base assumptions and divisibility data.
-/
set_option autoImplicit false
open OAI.NumberTheory.Beal

namespace SixOrbit

public theorem no_cube {a y : ℕ} (ha : 2 ≤ a) (he : a^7 + 1 = (a+1)*y^3) : False := by
  have h := (show (a:ℤ)^7+1=(a+1:ℤ)*(y:ℤ)^3 by exact_mod_cast he)
  let u := 3*(a:ℤ)^2-a
  let z := (a:ℤ)-2
  have hz : 0 ≤ z := by unfold z; omega
  have hp : (0:ℤ) < a+1 := by omega
  have hq : (y:ℤ)^3=(a:ℤ)^6-a^5+a^4-a^3+a^2-a+1 := by
    apply mul_left_cancel₀ hp.ne'
    rw [← h]; ring
  have lo : u^3 < (3*(y:ℤ))^3 := by
    rw [mul_pow,hq]
    apply sub_pos.mp
    convert (show (0:ℤ) < 18*z^4+118*z^3+303*z^2+345*z+161 by positivity) using 1
    unfold u z
    ring
  have hi : (3*(y:ℤ))^3 < (u+1)^3 := by
    rw [mul_pow,hq]
    apply sub_pos.mp
    convert (show (0:ℤ) < 9*z^4+80*z^3+249*z^2+348*z+170 by positivity) using 1
    unfold u z
    ring
  have hl := (Odd.strictMono_pow (by decide : Odd 3)).lt_iff_lt.mp lo
  have hr := (Odd.strictMono_pow (by decide : Odd 3)).lt_iff_lt.mp hi
  omega

public theorem reduce {a n y q : ℕ} (ha : 10000 ≤ a) (hy : 0 < y)
    (hq : q = 3 ∨ 5 ≤ q) (hn : n = 5 ∨ n = 7 ∨ 11 ≤ n)
    (hs : ¬2 ∣ y^q ∧ ¬3 ∣ y^q) (he : a^n + 1 = (a+1)*y^q) (h5 : n = 5 → 11 ≤ y) :
    n = 5 ∧ q < 127 := by
  rcases hn with rfl|rfl|hl
  · exact ⟨rfl,at_five ha (h5 rfl) hs he⟩
  · exfalso
    rcases hq with rfl|hq
    · exact no_cube (by omega : 2 ≤ a) he
    · exact seven ha (pow_pos hy q) hs he ((Full.pow hy q).mono hq)
  · exact (long ha hl (pow_pos hy q) hs he ((Full.pow hy q).mono (by omega))).elim

end SixOrbit
#print axioms SixOrbit.no_cube
#print axioms SixOrbit.reduce
