import Rectangular
import Result

/-!
# A partner of every nonzero rectangular tensor

Here the iteration is the right-associated direct sum with k copies of T.
All bounds use unrestricted products. The upper bounds for the two
specific tensors can also use cubes.
-/
noncomputable section
namespace DisjointCube
open Topology Filter

variable {A C E : Type}

theorem universal_partner {s : Three A C E} (hne : s ≠ 0) (r : ℕ) (hs : eq3 s r) :
    le3 (sum3 T s) (28+r) ∧ 28+r < 29+r := by
  cases r with
  | zero => exact False.elim (hne (le3_zero hs.1))
  | succ n =>
    exact ⟨partner_le T (m:=28) extended_exact.1 hs.1, by omega⟩

def Copies (I J : Type) : ℕ → Type
  | 0 => J
  | k+1 => I ⊕ Copies I J k

def copies (s : Three A C E) :
    (k : ℕ) → Three (Copies Slot A k) (Copies Side C k) (Copies Side E k)
  | 0 => s
  | k+1 => sum3 T (copies s k)

theorem copies_upper {s : Three A C E} {r : ℕ} (hr : 0 < r) (hs : le3 s r) (k : ℕ) :
    le3 (copies s k) (28*k+r) := by
  induction k with
  | zero => rw [mul_zero,zero_add]; exact hs
  | succ k ih =>
    obtain ⟨n,hn⟩ : ∃ n, 28*k+r = n+1 := ⟨28*k+r-1,by omega⟩
    rw [hn] at ih
    rw [show 28*(k+1)+r = 28+(n+1) by omega]
    exact partner_le T (m:=28) extended_exact.1 ih

theorem copies_partner (s : Three A C E) (hne : s ≠ 0) (r : ℕ) (hs : eq3 s r)
    (k : ℕ) (hk : 0 < k) :
    le3 (copies s k) (28*k+r) ∧ 28*k+r < 29*k+r := by
  have hr : 0 < r := Nat.pos_of_ne_zero fun he =>
    hne (le3_zero (he ▸ hs.1 : le3 s 0))
  exact ⟨copies_upper hr hs.1 k,by omega⟩

end DisjointCube
