import Border
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# The tensor and its direct sum with a scalar

An old block of size nine and a new block of size three are labelled by
elements of the group of order 28. The entry selector below describes the
tensor without exponentials, limits or floating-point data.
-/
noncomputable section
namespace RankOneAddition

abbrev G := ZMod 28
abbrev B := Fin 9
abbrev R := Fin 3
abbrev H := Fin 25
abbrev Z := Fin 2
abbrev Side := B ⊕ R
abbrev Slot := H ⊕ Z

def b : B → G := ![1,4,11,16,20,21,23,25,26]
def u : R → G := ![2,5,8]
def z : Z → G := ![7,10]
def freq : H → G :=
  ![1,2,3,4,5,6,8,9,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27]

def hind (g : G) : H :=
  ![0,0,1,2,3,4,5,0,6,7,0,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24]
    ⟨g.val,g.val_lt⟩

def pair : H → B × B :=
  ![(1,7),(0,0),(2,4),(2,5),(0,1),(2,6),(1,1),(2,8),(3,6),(0,2),
    (3,7),(3,8),(1,2),(5,6),(0,3),(4,8),(5,8),(1,3),(0,4),(0,5),
    (7,8),(0,6),(1,5),(0,7),(0,8)]

def left (i : B) : Side := .inl i
def right (j : R) : Side := .inr j

def pen (i j : R) : Option Z :=
  if i.val + j.val = 1 then some 0 else if i.val + j.val = 2 then some 1 else none

def entry : Side × Side → Option Slot
  | (.inl i, .inl j) => some (.inl (hind (b i + b j)))
  | (.inr i, .inr j) => (pen i j).map Sum.inr
  | _ => none

def T : Tensor ℂ Slot Side := fun s p => if entry p = some s then 1 else 0

/-- The scalar in the direct sum has all three indices equal to none. -/
def plusEntry : Option Side × Option Side → Option (Option Slot)
  | (some i, some j) => (entry (i,j)).map some
  | (none, none) => some none
  | _ => none

def Tplus : Tensor ℂ (Option Slot) (Option Side) :=
  fun s p => if plusEntry p = some s then 1 else 0

def pivot : Slot → Side × Side
  | .inl h => (left (pair h).1, left (pair h).2)
  | .inr i => (right 0, right (if i = 0 then 1 else 2))

def pivotPlus : Option Slot → Option Side × Option Side
  | some i => (some (pivot i).1, some (pivot i).2)
  | none => (none,none)

theorem num_slot : Fintype.card Slot = 27 := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]

theorem num_side : Fintype.card Side = 12 := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]

theorem num_plus_slot : Fintype.card (Option Slot) = 28 := by
  rw [Fintype.card_option,num_slot]

theorem num_plus_side : Fintype.card (Option Side) = 13 := by
  rw [Fintype.card_option,num_side]

set_option maxHeartbeats 2000000 in
theorem freq_pair : ∀ h, b (pair h).1 + b (pair h).2 = freq h := by decide

set_option maxHeartbeats 2000000 in
theorem hind_freq : ∀ h, hind (freq h) = h := by decide

set_option maxHeartbeats 2000000 in
theorem freq_sum : ∀ i j, freq (hind (b i + b j)) = b i + b j := by decide

theorem pivot_entry (i : Slot) : entry (pivot i) = some i := by
  cases i with
  | inl h =>
    change some (Sum.inl (hind (b (pair h).1 + b (pair h).2))) = _
    rw [freq_pair, hind_freq]
  | inr k => fin_cases k <;> rfl

theorem piv : Pivots T pivot := by
  intro i j
  simp only [T, pivot_entry, Option.some.injEq, eq_comm (a:=j)]

theorem pivPlus : Pivots Tplus pivotPlus := by
  intro i j
  have hp : plusEntry (pivotPlus j) = some j := by
    cases j with
    | none => rfl
    | some k =>
      change (entry ((pivot k).1, (pivot k).2)).map some = _
      rw [Prod.mk.eta, pivot_entry]
      rfl
  simp only [Tplus,hp,Option.some.injEq, eq_comm (a:=j)]

theorem Tplus_restrict (i : Slot) (p : Side × Side) :
    Tplus (some i) (some p.1,some p.2) = T i p := by
  simp only [Tplus,plusEntry,T,Prod.mk.eta]
  cases entry p <;> simp

def pencil (f : Z → ℂ) (i j : R) : ℂ :=
  match pen i j with
  | some k => f k
  | none => 0

@[simp] theorem oldval (y : Slot → ℂ) (i j : B) :
    act T y (left i,left j) = y (.inl (hind (b i + b j))) := by
  simp [act,T,entry,left]

@[simp] theorem lrval (y : Slot → ℂ) (i : B) (j : R) :
    act T y (left i, right j) = 0 := by simp [act,T,entry,left,right]

@[simp] theorem rlval (y : Slot → ℂ) (i : R) (j : B) :
    act T y (right i, left j) = 0 := by simp [act,T,entry,left,right]

@[simp] theorem penval (y : Slot → ℂ) (i j : R) :
    act T y (right i,right j) = pencil (fun k => y (.inr k)) i j := by
  cases hp : pen i j <;> simp [act,T,entry,right,pencil,hp]

theorem pen_symm (f : Z → ℂ) (i j : R) : pencil f i j = pencil f j i := by
  simp only [pencil,pen,add_comm i.val j.val]

theorem block_symm (y : Slot → ℂ) (i j : Side) : act T y (i,j) = act T y (j,i) := by
  cases i with
  | inl a =>
    cases j with
    | inl c =>
      change act T y (left a,left c) = act T y (left c,left a)
      rw [oldval,oldval, add_comm]
    | inr c => exact (lrval y a c).trans (rlval y c a).symm
  | inr a =>
    cases j with
    | inl c => exact (rlval y a c).trans (lrval y c a).symm
    | inr c =>
      change act T y (right a,right c) = act T y (right c,right a)
      rw [penval,penval,pen_symm]

theorem pencil_no_product (f : Z → ℂ) (v w : R → ℂ)
    (h : ∀ i j, v i * w j = pencil f i j) (i j : R) : v i * w j = 0 := by
  have det (l : R) : pencil f 0 l * pencil f l 0 = pencil f 0 0 * pencil f l l := by
    simp only [← h]
    ring
  have d1 : f 0 * f 0 = 0 * f 1 := det 1
  have d2 : f 1 * f 1 = 0 * 0 := det 2
  have hf : ∀ k, f k = 0 := by
    simp only [zero_mul, mul_eq_zero, or_self] at d1 d2
    intro k
    fin_cases k
    · exact d1
    · exact d2
  rw [h]
  unfold pencil
  cases pen i j <;> simp [hf]

end RankOneAddition
