import Characters

/-! # Fourier degeneration and the flattening of the extended tensor -/
noncomputable section
namespace RankOneAddition
open Topology Filter
namespace Fourier

def label : Option Side → G
  | none => 0
  | some (.inl i) => b i
  | some (.inr i) => u i

def step : Option Side → ℕ
  | none => 1
  | some (.inl _) => 0
  | some (.inr _) => 3

def out : Option Slot → G
  | none => 0
  | some (.inl i) => freq i
  | some (.inr i) => z i

def bin (g : G) : Option Slot :=
  if g = 0 then none else
  if g = 7 then some (.inr 0) else
  if g = 10 then some (.inr 1) else some (.inl (hind g))

def cost (g : G) : ℕ := if g = 0 then 2 else if g = 7 ∨ g = 10 then 6 else 0

set_option maxHeartbeats 1500000 in
theorem bin_out (i : Option Slot) : bin (out i) = i := by
  rcases i with _|h|k
  · rfl
  · revert h; decide
  · revert k; decide

theorem out_bin (g : G) : out (bin g) = g := by
  have hi : Function.Injective out := Function.LeftInverse.injective bin_out
  have he : Function.Bijective out :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hi, by rw [num_plus_slot,ZMod.card]⟩
  obtain ⟨i,rfl⟩ := he.2 g
  rw [bin_out]

def key (p : Option Side × Option Side) := label p.1 + label p.2
def weight (p : Option Side × Option Side) := step p.1 + step p.2

set_option maxHeartbeats 3500000 in
theorem data_ok (i j : Option Side) :
    cost (key (i,j)) ≤ weight (i,j) ∧
    plusEntry (i,j) = if weight (i,j) = cost (key (i,j)) then some (bin (key (i,j))) else none := by
  rcases i with _|i|i <;> rcases j with _|j|j <;> decide +revert

def family (t : ℂ) : Tensor ℂ (Option Slot) (Option Side) :=
  fun s p => if key p = out s then t ^ (weight p - cost (key p)) else 0

theorem special : family 0 = Tplus := by
  funext s p
  obtain ⟨i,j⟩ := p
  obtain ⟨hl,he⟩ := data_ok i j
  by_cases hw : weight (i,j) = cost (key (i,j))
  · rw [ite_eq_left hw] at he
    have hiff : bin (key (i,j)) = s ↔ key (i,j) = out s := by
      constructor
      · intro hh; rw [← hh,out_bin]
      · intro hh; rw [hh,bin_out]
    simp only [Tplus,he,Option.some.injEq,hiff,family,hw,Nat.sub_self,pow_zero]
  · rw [ite_eq_right hw] at he
    have hp : weight (i,j) - cost (key (i,j)) ≠ 0 :=
      Nat.ne_of_gt (Nat.sub_pos_of_lt (lt_of_le_of_ne hl (Ne.symm hw)))
    simp [Tplus,he,family,zero_pow hp]

theorem cont : Continuous family := by
  apply continuous_pi
  intro s
  apply continuous_pi
  intro p
  by_cases h : key p = out s
  · simp only [family, h, ↓reduceIte]
    exact continuous_id.pow _
  · simp only [family, h, ↓reduceIte]
    exact continuous_const

def term (t : ℂ) (k : G) (i : Option Side) := ch (label i) k * t ^ step i
def amp (t : ℂ) (s : Option Slot) (k : G) := ch (-out s) k / (28 * t ^ cost (out s))

theorem expansion (t : ℂ) (ht : t ≠ 0) (s : Option Slot) (p : Option Side × Option Side) :
    family t s p = act (prod (term t) (term t)) (amp t s) p := by
  have hs : act (prod (term t) (term t)) (amp t s) p =
      (∑ k, ch (key p - out s) k) * (t ^ weight p / (28 * t ^ cost (out s))) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    simp only [prod,term,amp,key,weight,sub_eq_add_neg,ch_add,pow_add,div_eq_mul_inv]
    ring
  rw [hs,ch_sum]
  simp only [sub_eq_zero,family]
  by_cases he : key p = out s
  · simp only [he,↓reduceIte]
    have hle : cost (out s) ≤ weight p := by
      rw [← he]
      exact (data_ok p.1 p.2).1
    rw [pow_sub₀ _ ht hle]
    field_simp
  · simp [he]

theorem in_closure : Tplus ∈ closure (SimpleSums G) := by
  rw [← special]
  apply mem_closure_of_tendsto (cont.tendsto (0:ℂ) |>.mono_left
    (show 𝓝[≠] (0:ℂ) ≤ 𝓝 (0:ℂ) from nhdsWithin_le_nhds))
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact ⟨amp t,term t,term t,expansion t ht⟩

end Fourier

theorem bigger_exact : BorderEq Tplus 28 := by
  refine ⟨BorderLE.of_mem Fourier.in_closure (ZMod.card 28).le, ?_⟩
  intro s h
  obtain ⟨x,y,hxy⟩ := reps (J := Fin s) (T := Tplus) h
  simpa only [num_plus_slot,Fintype.card_fin] using hxy.size pivPlus

theorem smaller_upper : BorderLE T 28 := by
  have hh := bigger_exact.1.restrict (some : Slot → Option Slot) (some : Side → Option Side)
  simpa only [Tplus_restrict] using hh

end RankOneAddition
