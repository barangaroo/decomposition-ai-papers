import Characters
import Dual

/-!
# Linear tests on the 28 retained points

The weights χ_b − 1 kill all products of old rows. Multiplying an unknown
by each old row and imposing these seven constraints leaves only the old
rows and the constant row. Eight dual tests remove this kernel.
-/
noncomputable section
namespace DisjointCube

theorem b_avoid : ∀ i, b i ≠ -1 := by decide
theorem b_nonzero : ∀ i, b i ≠ 0 := by decide
theorem freq_nonzero : ∀ h, freq h ≠ 0 := by decide
set_option maxHeartbeats 1800000 in
theorem freq_avoid : ∀ h i, -b i ≠ freq h := by decide

set_option maxHeartbeats 3500000 in
theorem covers (k : G) : k = 0 ∨ (∃ i, k = b i) ∨ ∃ h, k = -freq h := by
  have ht : ∀ i : Fin 29, (i.val:G) = 0 ∨ (∃ j, (i.val:G) = b j) ∨
      ∃ h, (i.val:G) = -freq h := by decide
  simpa using ht ⟨k.val,k.val_lt⟩

namespace Puncture
variable (P : Puncture)

def test (a c : G) := P.wt a - P.wt c

theorem tested (a c : G) (f : Slot → ℂ) :
    dot (P.test a c) f = P.coeff f a - P.coeff f c := by
  simp only [dot,test,coeff,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]

theorem ortho (a c d : G) : dot (P.test a c) (P.row d) =
    (if a = d then (1:ℂ) else 0) - (if c = d then 1 else 0) := by
  rw [P.tested,P.coeff_row,P.coeff_row]
  simp only [eq_comm (a:=d), sub_sub_sub_cancel_right]

theorem shift (a c d : G) (f : Slot → ℂ) :
    dot (P.test a c) (P.row d * f) = P.coeff f (a-d) - P.coeff f (c-d) := by
  have he (x : G) : P.coeff (P.row d * f) x = P.coeff f (x-d) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [wt,Pi.mul_apply,wt, neg_sub, sub_eq_add_neg, P.row_add]
    ring
  rw [P.tested, he, he]

def tb (i : B) := P.test (b i) (-1)
def th (i : H) := P.test (freq i) 0
def ann (i : B) := P.test (-b i) 0
def tc := P.test 0 (-1)

theorem dual_b (i j : B) :
    dot (P.tb i) (P.row (b j)) = if i = j then 1 else 0 := by
  simp only [tb,P.ortho,b_inj.eq_iff,Ne.symm (b_avoid j),↓reduceIte,sub_zero]

theorem dual_h (i j : H) :
    dot (P.th i) (P.row (freq j)) = if i = j then 1 else 0 := by
  simp only [th,P.ortho,freq_inj.eq_iff,Ne.symm (freq_nonzero j),↓reduceIte,sub_zero]

theorem kills (i : B) (h : H) : dot (P.ann i) (P.row (freq h)) = 0 := by
  simp [ann,P.ortho, freq_avoid, Ne.symm (freq_nonzero h)]

theorem ann_nonzero (i : B) : ∃ j, P.ann i j ≠ 0 := by
  by_contra! h
  have hv : dot (P.ann i) (P.row 0) = -1 := by
    simp [ann,P.ortho,b_nonzero]
  simp [dot,h] at hv

theorem kernel (f : Slot → ℂ) (hb : ∀ i, dot (P.tb i) f = 0)
    (hc : dot P.tc f = 0) (hk : ∀ i j, dot (P.ann i) (P.row (b j) * f) = 0) :
    ∀ j, f j = 0 := by
  have h (i j) : P.coeff f (-(b i + b j)) = P.coeff f (-b j) := by
    have hv := hk i j
    rw [ann,P.shift,zero_sub,sub_eq_zero] at hv
    rw [neg_add,← sub_eq_add_neg]
    exact hv
  have hn (i) : P.coeff f (-b i) = P.coeff f (-1) := by
    rw [← h 0, add_comm]
    exact h i 0
  have he (k) : P.coeff f k = P.coeff f (-1) := by
    rcases covers k with rfl | ⟨i,rfl⟩ | ⟨i,rfl⟩
    · rw [tc,P.tested,sub_eq_zero] at hc
      exact hc
    · exact sub_eq_zero.mp ((P.tested _ _ _).symm.trans (hb i))
    · rw [← freq_pair,h,hn]
  intro j
  rw [← P.expand f j]
  simp only [he,← Finset.mul_sum,P.all_zero,mul_zero]

theorem ann_eq (i : B) (j : Slot) :
    P.ann i j = (P.row (b i) j - 1) / 29 := by
  simp [ann,test,wt,sub_div]

end Puncture
end DisjointCube
