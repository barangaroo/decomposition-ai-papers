import Characters
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# A simultaneous degeneration for two symmetric cubics

The target rank notion here uses actual tensor cubes, without coefficients.
The common scalar in the Fourier sum is absorbed using a complex cube root.
-/
noncomputable section
open Filter Topology
namespace DisjointCube

variable {X Y J : Type}

def Cubes (J : Type) [Fintype J] : Set (Tensor ℂ X X) :=
  {F | ∃ u : J → X → ℂ, ∀ i p, F i p = ∑ j, u j i * (u j p.1 * u j p.2)}

def SymLE (F : Tensor ℂ X X) (r : ℕ) := F ∈ closure (Cubes (Fin r))
def SymEq (F : Tensor ℂ X X) (r : ℕ) := SymLE F r ∧ ∀ s, SymLE F s → r ≤ s

theorem SymLE.ordinary {F : Tensor ℂ X X} {r : ℕ} (h : SymLE F r) : BorderLE F r := by
  refine closure_mono ?_ h
  rintro t ⟨u,hu⟩
  exact ⟨fun i j => u j i,u,u,hu⟩

theorem SymLE.restrict {F : Tensor ℂ X X} {r : ℕ} (h : SymLE F r) (a : Y → X) :
    SymLE (fun i p => F (a i) (a p.1,a p.2)) r := by
  let d : Tensor ℂ X X → Tensor ℂ Y Y := fun t i p => t (a i) (a p.1,a p.2)
  have hd : Set.MapsTo d (Cubes (Fin r)) (Cubes (Fin r)) := by
    rintro t ⟨u,ht⟩
    exact ⟨fun j => u j ∘ a, fun i p => ht (a i) (a p.1,a p.2)⟩
  have cd : Continuous d := continuous_pi fun i => continuous_pi fun p =>
    (continuous_apply _).comp (continuous_apply (a i))
  exact hd.closure cd h

namespace Fourier

def label : Option Side → G
  | none => 0
  | some (.inl i) => b i
  | some (.inr h) => -freq h
def step : Option Side → ℕ
  | none => 1
  | some (.inl _) => 0
  | some (.inr _) => 3
def key (i j k : Option Side) := label i + label j + label k
def cost (i j k : Option Side) := step i + step j + step k

theorem pair_ne : ∀ i j, b i + b j ≠ 0 := by decide
theorem old_ne : ∀ i, b i ≠ 0 := by decide
set_option maxHeartbeats 3000000 in
theorem triple_ne : ∀ i j k, b i + b j + b k ≠ 0 := by decide

theorem low (i j k : Option Side) (h : key i j k = 0) : 3 ≤ cost i j k := by
  rcases i with _|i|i <;> rcases j with _|j|j <;> rcases k with _|k|k <;>
    first | (simp only [cost,step]; decide) |
      simp [key,label,old_ne,pair_ne,triple_ne] at h

def family (t : ℂ) : Tensor ℂ (Option Side) (Option Side) :=
  fun i p => if key i p.1 p.2 = 0 then t ^ (cost i p.1 p.2 - 3) else 0

theorem special : family 0 = Tplus := by
  have x (i j : B) (h : H) : (b i + b j + -freq h = 0) ↔ b i + b j = freq h := by
    rw [← sub_eq_add_neg,sub_eq_zero]
  have y (i j : B) (h : H) : (b i + -freq h + b j = 0) ↔ b i + b j = freq h := by
    rw [add_right_comm,x]
  have z (i j : B) (h : H) : (-freq h + b i + b j = 0) ↔ b i + b j = freq h := by
    rw [add_comm (-freq h),y]
  funext i p
  rcases p with ⟨j,k⟩
  rcases i with _|i|i <;> rcases j with _|j|j <;> rcases k with _|k|k <;>
    simp [family,cost,key,label,step,Tplus,T,mask,old_ne,pair_ne,triple_ne,x,y,z]

theorem cont : Continuous family := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro p
  by_cases h : key i p.1 p.2 = 0
  · simp only [family,h,↓reduceIte]
    exact continuous_id.pow _
  · simp only [family,h,↓reduceIte]
    exact continuous_const

def term (t : ℂ) (k : G) (i : Option Side) := ch (label i) k * t ^ step i

theorem expansion (t : ℂ) (ht : t ≠ 0) : family t ∈ Cubes (Fin 29) := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (1 / (29*t^3)) (by decide : 0 < 3)
  let e : Fin 29 ≃ G := Fintype.equivOfCardEq (by rw [Fintype.card_fin,ZMod.card])
  refine ⟨fun j i => r * term t (e j) i, fun i p => ?_⟩
  have hh (j : G) : r * term t j i * (r * term t j p.1 * (r * term t j p.2)) =
      ch (key i p.1 p.2) j * (r^3 * t ^ cost i p.1 p.2) := by
    simp only [term,key,cost,ch_add,pow_add]
    ring
  simp only [hh,← Finset.sum_mul]
  rw [e.sum_comp (ch _),ch_sum,hr]
  unfold family
  split
  next h =>
    rw [pow_sub₀ _ ht (low _ _ _ h)]
    field_simp
  · simp

theorem in_closure : SymLE Tplus 29 := by
  rw [← special]
  apply mem_closure_of_tendsto (cont.tendsto (0:ℂ) |>.mono_left
    (show 𝓝[≠] (0:ℂ) ≤ 𝓝 (0:ℂ) from nhdsWithin_le_nhds))
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact expansion t ht

end Fourier

theorem bigger_exact : BorderEq Tplus 29 := by
  refine ⟨Fourier.in_closure.ordinary, ?_⟩
  intro s h
  obtain ⟨x,y,hxy⟩ := reps (J := Fin s) (T := Tplus) h
  simpa only [num_plus_slot,Fintype.card_fin] using hxy.size pivPlus

theorem smaller_upper : SymLE T 29 := by
  have hh := Fourier.in_closure.restrict (some : Side → Option Side)
  simpa only [Tplus_restrict] using hh

end DisjointCube
