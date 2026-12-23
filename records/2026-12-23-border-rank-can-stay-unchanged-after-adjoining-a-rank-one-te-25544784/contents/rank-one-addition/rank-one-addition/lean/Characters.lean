import Example
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.FieldSimp

/-! # Fourier identities for the order-28 group and its punctures -/
noncomputable section
namespace RankOneAddition

def ch (a j : G) : ℂ := ZMod.stdAddChar (j * a)

@[simp] theorem ch_zero (j : G) : ch 0 j = 1 := by
  simp [ch, AddChar.map_zero_eq_one]

@[simp] theorem ch_at_zero (a : G) : ch a 0 = 1 := by
  simp [ch, AddChar.map_zero_eq_one]

theorem ch_add (a c j : G) : ch (a+c) j = ch a j * ch c j := by
  rw [ch,mul_add,AddChar.map_add_eq_mul]
  rfl

theorem ch_add' (a i j : G) : ch a (i+j) = ch a i * ch a j := by
  rw [ch,add_mul,AddChar.map_add_eq_mul]
  rfl

theorem ch_swap (a j : G) : ch a j = ch j a := by simp only [ch,mul_comm j a]

@[simp] theorem ch_cancel (a j : G) : ch a j * ch (-a) j = 1 := by
  rw [← ch_add,add_neg_cancel,ch_zero]

@[simp] theorem ch_ne (a j : G) : ch a j ≠ 0 := by
  intro h
  have := ch_cancel a j
  simp [h] at this

theorem ch_sub (a c j : G) : ch (a-c) j = ch a j / ch c j := by
  apply (eq_div_iff (ch_ne c j)).mpr
  rw [← ch_add, sub_add_cancel]

theorem ch_sub' (a i j : G) : ch a (i-j) = ch a i / ch a j := by
  rw [ch_swap, ch_sub, ch_swap i, ch_swap j]

theorem ch_sum (a : G) : ∑ j : G, ch a j = if a = 0 then (28 : ℂ) else 0 := by
  unfold ch
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar 28)]
  split <;> simp [ZMod.card]

theorem roots_list (s : ℂ) (hs : s^28 = 1) : ∃ j : G, ch 25 j = s := by
  have hp (m : ℕ) : (ZMod.stdAddChar (1:G)) ^ m = ZMod.stdAddChar (m:G) := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  have hr : IsPrimitiveRoot (ZMod.stdAddChar (1:G)) 28 := by
    apply IsPrimitiveRoot.mk_of_lt _ (by decide)
    · rw [hp, ZMod.natCast_self, AddChar.map_zero_eq_one]
    intro m hm hm' he
    rw [hp, ← (ZMod.stdAddChar (N:=28)).map_zero_eq_one] at he
    have he' := ZMod.injective_stdAddChar he
    exact Nat.not_dvd_of_pos_of_lt hm hm' ((ZMod.natCast_eq_zero_iff _ _).mp he')
  obtain ⟨m, _, h⟩ := hr.eq_pow_of_pow_eq_one hs
  refine ⟨(m:G)*9, ?_⟩
  rw [ch, mul_assoc, show (9:G)*25 = 1 by decide, mul_one, ← hp, h]

/-- A puncture records 27 distinct labels and the one missing label. -/
structure Puncture where
  idx : Slot → G
  missing : G
  inj : Function.Injective idx
  absent : ∀ j, idx j ≠ missing

theorem get_puncture (g : Slot → G) :
    ∃ a : G, ∀ j, g j ≠ a := by
  by_contra! h
  have := Fintype.card_le_of_surjective g h
  rw [ZMod.card,num_slot] at this
  exact (by decide : ¬ 28 ≤ 27) this

namespace Puncture
variable (P : Puncture)

def rel (j : Slot) := P.idx j - P.missing

theorem rel_ne (j : Slot) : P.rel j ≠ 0 := sub_ne_zero.mpr (P.absent j)

def all : Option Slot → G
  | none => 0
  | some j => P.rel j

theorem all_bij : Function.Bijective P.all := by
  have hi : Function.Injective P.all := by
    intro j k h
    cases j <;> cases k
    · rfl
    · exact False.elim (P.rel_ne _ h.symm)
    · exact False.elim (P.rel_ne _ h)
    · exact congrArg some (P.inj (sub_left_inj.mp h))
  exact (Fintype.bijective_iff_injective_and_card P.all).mpr
    ⟨hi, by rw [num_plus_slot,ZMod.card]⟩

theorem punct_sum (f : G → ℂ) : ∑ j, f (P.rel j) = ∑ j, f j - f 0 := by
  let e := Equiv.ofBijective P.all P.all_bij
  have he := e.sum_comp f
  rw [Fintype.sum_option] at he
  exact eq_sub_of_add_eq (by rw [add_comm]; exact he)

/-- Character, in coordinates translated so that the omitted point is zero. -/
def row (a : G) (j : Slot) : ℂ := ch a (P.rel j)

@[simp] theorem row_zero (j : Slot) : P.row 0 j = 1 := ch_zero _

theorem row_add (a c : G) (j : Slot) : P.row (a+c) j = P.row a j * P.row c j :=
  ch_add _ _ _

def wt (a : G) (j : Slot) : ℂ := P.row (-a) j / 28

def coeff (f : Slot → ℂ) (a : G) : ℂ := ∑ j, P.wt a j * f j

theorem coeff_row (a c : G) :
    P.coeff (P.row c) a = (if c = a then (1:ℂ) else 0) - 1/28 := by
  have h : P.coeff (P.row c) a = (∑ j, ch (c-a) (P.rel j)) / 28 := by
    simp only [coeff,wt,row,div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [sub_eq_add_neg,ch_add]
    ring
  rw [h,P.punct_sum (ch (c-a)), ch_sum, ch_at_zero]
  simp only [sub_eq_zero]
  split <;> norm_num

theorem expand (f : Slot → ℂ) (j : Slot) :
    ∑ a, P.coeff f a * P.row a j = f j := by
  have hsum (k : Slot) :
      (∑ a, P.wt a k * f k * P.row a j) = if k = j then f k else (0:ℂ) := by
    calc
      _ = (∑ a, ch (P.rel j - P.rel k) a) * (f k / 28) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro a _
        rw [wt,row,row, ch_swap (P.rel j - P.rel k) a]
        rw [sub_eq_add_neg, ch_add', ch_swap a (-P.rel k), ch_swap (-a) (P.rel k)]
        have ht : ch (-P.rel k) a = ch (P.rel k) (-a) := by simp [ch]
        rw [ht]
        ring
      _ = _ := by
        rw [ch_sum]
        have he : P.rel j = P.rel k ↔ k = j := by
          rw [rel,rel,sub_left_inj,P.inj.eq_iff,eq_comm]
        simp only [sub_eq_zero,he]
        split <;> ring
  simp only [coeff,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [hsum]
  simp

theorem all_zero (j : Slot) : ∑ a, P.row a j = 0 := by
  simp only [row, ch_swap _ (P.rel j), ch_sum, ite_eq_right (P.rel_ne j)]

end Puncture
end RankOneAddition
