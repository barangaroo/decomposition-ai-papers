import Characters
import Dual
import Mathlib.Tactic.IntervalCases

/-!
# Multipliers after deletion of a label

Subtracting two punctured Fourier weights removes the single relation.
Products with the nine old rows then equate triples of coefficients. After
the old components are killed by the nine dual tests, the only possibility
is a constant row.
-/
noncomputable section
namespace RankOneAddition

theorem b_inj : Function.Injective b := by
  have hc : ∀ i j, b i = b j → i = j := by decide
  exact fun _ _ h => hc _ _ h

theorem freq_inj : Function.Injective freq := Function.LeftInverse.injective hind_freq

theorem b_avoid : ∀ i, b i ≠ 7 := by decide

theorem freq_avoid : ∀ i, freq i ≠ 0 ∧ freq i ≠ 7 ∧ freq i ≠ 10 := by decide

set_option maxHeartbeats 700000 in
theorem connected (a : G → ℂ)
    (h7 : ∀ i, a (7 - b i) = a (0 - b i))
    (h10 : ∀ i, a (10 - b i) = a (0 - b i))
    (hb : ∀ i, a (b i) = a 7) (k : G) (hk : k ≠ 0) : a k = a 7 := by
  have e7 : a 7 = a 7 := rfl
  have e14 : a 14 = a 7 := (show a 14 = a 7 from h7 5).trans e7
  have e17 : a 17 = a 7 := (show a 17 = a 7 from h10 5).trans e7
  have e1 : a 1 = a 7 := (show a 1 = a 7 from hb 0).trans e7
  have e4 : a 4 = a 7 := (show a 4 = a 7 from hb 1).trans e7
  have e11 : a 11 = a 7 := (show a 11 = a 7 from hb 2).trans e7
  have e16 : a 16 = a 7 := (show a 16 = a 7 from hb 3).trans e7
  have e20 : a 20 = a 7 := (show a 20 = a 7 from hb 4).trans e7
  have e21 : a 21 = a 7 := (show a 21 = a 7 from hb 5).trans e7
  have e23 : a 23 = a 7 := (show a 23 = a 7 from hb 6).trans e7
  have e25 : a 25 = a 7 := (show a 25 = a 7 from hb 7).trans e7
  have e26 : a 26 = a 7 := (show a 26 = a 7 from hb 8).trans e7
  have e24 : a 24 = a 7 := (show a 24 = a 17 from h7 2).trans e17
  have e27 : a 27 = a 7 := (show a 27 = a 17 from h10 2).trans e17
  have e6 : a 6 = a 7 := (show a 6 = a 27 from h7 0).trans e27
  have e9 : a 9 = a 7 := (show a 9 = a 27 from h10 0).trans e27
  have e3 : a 3 = a 7 := (show a 3 = a 24 from h7 1).trans e24
  have e10 : a 10 = a 7 := (show a 10 = a 3 from h7 7).trans e3
  have e13 : a 13 = a 7 := (show a 13 = a 3 from h10 7).trans e3
  have e2 : a 2 = a 7 := (show a 9 = a 2 from h7 8).symm.trans e9
  have e12 : a 12 = a 7 := (show a 12 = a 2 from h10 8).trans e2
  have e19 : a 19 = a 7 := (show a 19 = a 12 from h7 3).trans e12
  have e22 : a 22 = a 7 := (show a 22 = a 12 from h10 3).trans e12
  have e5 : a 5 = a 7 := (show a 12 = a 5 from h7 6).symm.trans e12
  have e15 : a 15 = a 7 := (show a 15 = a 5 from h10 6).trans e5
  have e8 : a 8 = a 7 := (show a 15 = a 8 from h7 4).symm.trans e15
  have e18 : a 18 = a 7 := (show a 18 = a 8 from h10 4).trans e8
  obtain ⟨n,hn,rfl⟩ : ∃ n : ℕ, n < 28 ∧ (n:G) = k :=
    ⟨k.val,k.val_lt,ZMod.natCast_zmod_val _⟩
  interval_cases n
  · exact False.elim (hk rfl)
  · exact e1
  · exact e2
  · exact e3
  · exact e4
  · exact e5
  · exact e6
  · exact e7
  · exact e8
  · exact e9
  · exact e10
  · exact e11
  · exact e12
  · exact e13
  · exact e14
  · exact e15
  · exact e16
  · exact e17
  · exact e18
  · exact e19
  · exact e20
  · exact e21
  · exact e22
  · exact e23
  · exact e24
  · exact e25
  · exact e26
  · exact e27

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

def tb (i : B) := P.test (b i) 7
def th (i : H) := P.test (freq i) 0

theorem dual_b (i j : B) :
    dot (P.tb i) (P.row (b j)) = if i = j then 1 else 0 := by
  simp only [tb,P.ortho,b_inj.eq_iff,Ne.symm (b_avoid j),↓reduceIte,sub_zero]

theorem dual_h (i j : H) :
    dot (P.th i) (P.row (freq j)) = if i = j then 1 else 0 := by
  simp only [th,P.ortho,freq_inj.eq_iff,Ne.symm (freq_avoid j).1,↓reduceIte,sub_zero]

theorem kills (a : G) (ha : a = 7 ∨ a = 10) (i : H) :
    dot (P.test a 0) (P.row (freq i)) = 0 := by
  obtain ⟨e0,e7,e10⟩ := freq_avoid i
  rcases ha with rfl|rfl <;> simp [P.ortho,e0.symm,e7.symm,e10.symm]

theorem count (a : G) (ha : a = 7 ∨ a = 10) :
    dot (P.test a 0) (fun _ => 1) = -1 := by
  have hh := P.ortho a 0 0
  rcases ha with rfl|rfl
  · simpa only [show P.row 0 = (fun _ => 1) from funext P.row_zero,
      show (7:G) ≠ 0 by decide,↓reduceIte,zero_sub] using hh
  · simpa only [show P.row 0 = (fun _ => 1) from funext P.row_zero,
      show (10:G) ≠ 0 by decide,↓reduceIte,zero_sub] using hh

theorem constant_row (f : Slot → ℂ)
    (hb : ∀ i, dot (P.tb i) f = 0)
    (hm : ∀ a : G, a = 7 ∨ a = 10 → ∀ i, dot (P.test a 0) (P.row (b i) * f) = 0) :
    ∃ c, ∀ j, f j = c := by
  have h7 (i) : P.coeff f (7 - b i) = P.coeff f (0 - b i) :=
    sub_eq_zero.mp ((P.shift 7 0 (b i) f).symm.trans (hm 7 (.inl rfl) i))
  have h10 (i) : P.coeff f (10 - b i) = P.coeff f (0 - b i) :=
    sub_eq_zero.mp ((P.shift 10 0 (b i) f).symm.trans (hm 10 (.inr rfl) i))
  have hh (i) : P.coeff f (b i) = P.coeff f 7 :=
    sub_eq_zero.mp ((P.tested (b i) 7 f).symm.trans (hb i))
  have hall := connected (P.coeff f) h7 h10 hh
  refine ⟨P.coeff f 0 - P.coeff f 7,fun j => ?_⟩
  calc
    f j = ∑ a, (P.coeff f a - P.coeff f 7) * P.row a j := by
      rw [show (∑ a, (P.coeff f a - P.coeff f 7) * P.row a j) =
          (∑ a, P.coeff f a * P.row a j) - P.coeff f 7 * (∑ a, P.row a j) by
            simp only [sub_mul,Finset.sum_sub_distrib,Finset.mul_sum],
        P.expand,P.all_zero,mul_zero,sub_zero]
    _ = _ := by
      rw [Finset.sum_eq_single (0:G)]
      · rw [P.row_zero,mul_one]
      · intro a _ ha
        rw [hall a ha,sub_self,zero_mul]
      · simp

end Puncture
end RankOneAddition
