import Rectangular
import Result

/-!
# A partner of every nonzero rectangular tensor

Here the iteration is the right-associated direct sum with k copies of T.
All bounds use unrestricted products. The upper bounds for the two
specific tensors can also use equal second and third factors.
-/
noncomputable section
namespace RankOneAddition
open Topology Filter

def sameSums (I X : Type) (J : Type) [Fintype J] : Set (Tensor ℂ I X) :=
  {t | ∃ (a : I → J → ℂ) (x : J → X → ℂ), ∀ i p, t i p = act (prod x x) (a i) p}

theorem same_factors :
    T ∈ closure (sameSums Slot Side G) ∧
    withScalar T ∈ closure (sameSums (Option Slot) (Option Side) G) := by
  rw [direct_sum]
  have h : Tplus ∈ closure (sameSums (Option Slot) (Option Side) G) := by
    rw [← Fourier.special]
    apply mem_closure_of_tendsto ((Fourier.cont.tendsto (0:ℂ)).mono_left
      (show 𝓝[≠] (0:ℂ) ≤ 𝓝 (0:ℂ) from nhdsWithin_le_nhds))
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ⟨Fourier.amp t,Fourier.term t,Fourier.expansion t ht⟩
  refine ⟨?_,h⟩
  let d : Tensor ℂ (Option Slot) (Option Side) → Tensor ℂ Slot Side :=
    fun t i p => t (some i) (some p.1,some p.2)
  have hc : Continuous d := continuous_pi fun _ => continuous_pi fun _ =>
    (continuous_apply _).comp (continuous_apply _)
  have hd : Set.MapsTo d (sameSums (Option Slot) (Option Side) G) (sameSums Slot Side G) := by
    rintro a ⟨l,x,hx⟩
    exact ⟨l ∘ some, fun k => x k ∘ some, fun i p => hx (some i) (some p.1,some p.2)⟩
  have hp : d Tplus = T := funext fun i => funext (Tplus_restrict i)
  rw [← hp]
  exact hd.closure hc h

variable {A C E : Type}

theorem universal_partner {s : Three A C E} (hne : s ≠ 0) (r : ℕ) (hs : eq3 s r) :
    le3 (sum3 T s) (27+r) ∧ 27+r < 28+r := by
  cases r with
  | zero => exact False.elim (hne (le3_zero hs.1))
  | succ n =>
    exact ⟨partner_le T (m:=27) theorem_one.2.2.2.2.2.1 hs.1, by omega⟩

def Copies (I J : Type) : ℕ → Type
  | 0 => J
  | k+1 => I ⊕ Copies I J k

def copies (s : Three A C E) :
    (k : ℕ) → Three (Copies Slot A k) (Copies Side C k) (Copies Side E k)
  | 0 => s
  | k+1 => sum3 T (copies s k)

theorem copies_upper {s : Three A C E} {r : ℕ} (hr : 0 < r) (hs : le3 s r) (k : ℕ) :
    le3 (copies s k) (27*k+r) := by
  induction k with
  | zero => rw [mul_zero,zero_add]; exact hs
  | succ k ih =>
    obtain ⟨n,hn⟩ : ∃ n, 27*k+r = n+1 := ⟨27*k+r-1,by omega⟩
    rw [hn] at ih
    rw [show 27*(k+1)+r = 27+(n+1) by omega]
    exact partner_le T (m:=27) theorem_one.2.2.2.2.2.1 ih

theorem copies_partner (s : Three A C E) (hne : s ≠ 0) (r : ℕ) (hs : eq3 s r)
    (k : ℕ) (hk : 0 < k) :
    le3 (copies s k) (27*k+r) ∧ 27*k+r < 28*k+r := by
  have hr : 0 < r := Nat.pos_of_ne_zero fun he =>
    hne (le3_zero (he ▸ hs.1 : le3 s 0))
  exact ⟨copies_upper hr hs.1 k,by omega⟩

end RankOneAddition
