import HxDescent
import HxSound

set_option autoImplicit false
set_option exponentiation.threshold 500
namespace OAI.NumberTheory.Beal.Edwards.Simple

theorem noBad {z y : ℤ} (b : Bad z y) : False := by
  obtain ⟨_,_,_,_,o⟩ := descent b
  exact Search.impossible o

theorem finite2 {x y w : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hw : w ≠ 0)
    (g : y.gcd w = 1) (e : x^2 + y^5 + w^3 = 0)
    (h : max (y.natAbs^5) (w.natAbs^3) < 2^420) (f : Full 2 w.natAbs) : False := by
  refine noBad (z:=y) (y:=w) ⟨hy,hw,g,h.le,⟨x.natAbs,Int.natAbs_pos.mpr hx,?_⟩,f⟩
  rw [Int.natCast_natAbs,sq_abs]
  rw [add_rotate] at e
  exact e

#print axioms finite2
end OAI.NumberTheory.Beal.Edwards.Simple
