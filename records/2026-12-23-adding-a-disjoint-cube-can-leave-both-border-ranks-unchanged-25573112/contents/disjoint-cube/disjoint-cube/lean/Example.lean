import Border
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# A symmetric zero-one tensor in 28 variables

The value is one precisely when two labels of B add to the label in H.
The three positions of the unique H index all give the same rule.
-/
noncomputable section
namespace DisjointCube

abbrev G := ZMod 29
abbrev B := Fin 7
abbrev H := Fin 21
abbrev R := H
abbrev Side := B ⊕ H
abbrev Slot := Side

def b : B → G := ![1,7,16,20,23,24,25]
def freq : H → G := ![1,2,3,7,8,10,11,12,14,15,16,17,18,19,20,21,23,24,25,26,27]

def hind (g : G) : H :=
  ![0,0,1,2,0,0,0,3,4,0,5,6,7,0,8,9,10,11,12,13,14,15,0,16,17,18,19,20,0] ⟨g.val,g.val_lt⟩
def bindx (g : G) : B :=
  ![0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,2,0,0,0,3,0,0,4,5,6,0,0,0] ⟨g.val,g.val_lt⟩

def pair : H → B × B :=
  ![(1,4),(0,0),(1,6),(2,3),(0,1),(2,4),(2,5),(2,6),(1,1),(3,5),
    (3,6),(0,2),(4,5),(4,6),(5,6),(0,3),(1,2),(0,4),(0,5),(0,6),(1,3)]

def left (i : B) : Side := .inl i
def right (j : H) : Side := .inr j

def mask (i j : B) (h : H) : ℂ := if b i + b j = freq h then 1 else 0

def T : Tensor ℂ Side Side
  | .inl i, (.inl j, .inr h) => mask i j h
  | .inl i, (.inr h, .inl j) => mask i j h
  | .inr h, (.inl i, .inl j) => mask i j h
  | _, _ => 0

def Tplus : Tensor ℂ (Option Side) (Option Side)
  | some i, (some j,some k) => T i (j,k)
  | none, (none,none) => 1
  | _, _ => 0

def atB (i j : B) := hind (b i + b j)

def pivot : Side → Side × Side
  | .inr h => (left (pair h).1, left (pair h).2)
  | .inl i => (left 0, right (atB i 0))

def pivotPlus : Option Side → Option Side × Option Side
  | some i => (some (pivot i).1, some (pivot i).2)
  | none => (none,none)

theorem num_slot : Fintype.card Slot = 28 := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]

theorem num_plus_slot : Fintype.card (Option Slot) = 29 := by
  rw [Fintype.card_option,num_slot]

set_option maxHeartbeats 2000000 in
theorem freq_pair : ∀ h, b (pair h).1 + b (pair h).2 = freq h := by decide

set_option maxHeartbeats 2000000 in
theorem hind_freq : ∀ h, hind (freq h) = h := by decide

theorem bindx_b : ∀ i, bindx (b i) = i := by decide

set_option maxHeartbeats 2000000 in
theorem freq_sum : ∀ i j, freq (atB i j) = b i + b j := by decide

theorem freq_inj : Function.Injective freq :=
  Function.LeftInverse.injective hind_freq

theorem b_inj : Function.Injective b :=
  Function.LeftInverse.injective bindx_b

theorem mask_at (k i j : B) : mask k j (atB i j) = if k = i then 1 else 0 := by
  simp [mask,freq_sum,b_inj.eq_iff]

theorem mask_old (i j : B) (h : H) :
    mask i j h = if h = atB i j then 1 else 0 := by
  simp only [mask, ← freq_sum i j, freq_inj.eq_iff, eq_comm (a := h)]

theorem piv : Pivots T pivot := by
  rintro (i|h) (j|k)
  · simp only [Sum.inl.injEq]
    exact mask_at i j 0
  · simp [T,pivot,left]
  · simp [T,pivot,left,right]
  · simp [T,pivot,left,mask,freq_pair,freq_inj.eq_iff,eq_comm (a:=h)]

theorem pivPlus : Pivots Tplus pivotPlus := by
  rintro (i|i) (j|j)
  · rfl
  · simp [Tplus,pivotPlus]
  · simp [Tplus,pivotPlus]
  · simp only [pivotPlus,Tplus,Prod.mk.eta,Option.some.injEq]
    exact piv i j

theorem Tplus_restrict (i : Side) (p : Side × Side) :
    Tplus (some i) (some p.1,some p.2) = T i p := rfl

def mix (x : B → ℂ) (j : B) (h : H) := ∑ i, x i * mask i j h
theorem mix_at (x : B → ℂ) (i j : B) : mix x j (atB i j) = x i := by
  simp [mix,mask_at]

@[simp] theorem oldval (y : Slot → ℂ) (i j : B) :
    act T y (left i,left j) = y (right (atB i j)) := by
  simp [act,T,left,right,Fintype.sum_sum_type,mask_old]

@[simp] theorem lrval (y : Slot → ℂ) (i : B) (j : H) :
    act T y (left i, right j) = mix (y ∘ left) i j := by
  simp [act,T,left,right,Fintype.sum_sum_type,mix]

@[simp] theorem rrval (y : Slot → ℂ) (i j : H) :
    act T y (right i,right j) = 0 := by
  simp [act,T,right]

theorem block_symm (y : Slot → ℂ) (i j : Side) : act T y (i,j) = act T y (j,i) := by
  apply Finset.sum_congr rfl
  rintro (x|x) _
  all_goals cases i <;> cases j <;> simp [T,mask,add_comm]
end DisjointCube
