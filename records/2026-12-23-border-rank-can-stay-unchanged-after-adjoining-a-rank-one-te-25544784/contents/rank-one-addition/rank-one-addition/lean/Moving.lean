import Limits
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Ring

/-!
# Moving linear systems

Columns reducing to an injective family stay injective. Moreover one can read
off an unknown's reduction from that of its image. The proof normalizes
a possible error, so no inverse matrix continuity theorems are needed.
-/

noncomputable section
namespace RankOneAddition
variable {I J L F : Type*} [Fintype I] [Field F]

def act (A : I → J → F) (x : I → F) (j : J) : F := ∑ i, x i * A i j

def Free (A : I → J → F) := ∀ x, (∀ j, act A x j = 0) → ∀ i, x i = 0

theorem act_sub (A : I → J → F) (x y : I → F) (j : J) :
    act A (x - y) j = act A x j - act A y j := by
  simp only [act, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem act_div (A : I → J → F) (x : I → F) (a : F) (j : J) :
    act A (fun i => x i / a) j = act A x j / a := by
  simp only [act, div_eq_mul_inv, Finset.sum_mul, mul_right_comm _ a⁻¹]

def actL (A : I → J → F) : (I → F) →ₗ[F] J → F where
  toFun := act A
  map_add' := by
    intro x y
    funext j
    simp only [act, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro a x
    funext j
    simp only [act, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem Free.inj {A : I → J → F} (h : Free A) : Function.Injective (actL A) := by
  intro x y he
  have hf (j : J) : act A (x - y) j = 0 := by
    rw [act_sub]
    exact sub_eq_zero.mpr (congrFun he j)
  exact sub_eq_zero.mp (funext (h _ hf))

theorem Free.solve [Fintype J] {A : I → J → F} (h : Free A)
    (hc : Fintype.card I = Fintype.card J) (y : J → F) : ∃ x, ∀ j, act A x j = y j := by
  have hd : Module.finrank F (I → F) = Module.finrank F (J → F) := by
    rw [Module.finrank_pi, Module.finrank_pi, hc]
  obtain ⟨x,hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp h.inj y
  exact ⟨x, congrFun hx⟩

theorem act_assoc [Fintype J] (A : I → J → F) (B : J → L → F)
    (x : I → F) (l : L) :
    act (fun i => act B (A i)) x l = act B (act A x) l := by
  simp only [act, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem Free.flip [Fintype J] {A : I → J → F} (h : Free A)
    (hc : Fintype.card I = Fintype.card J) : Free (fun j i => A i j) := by
  classical
  intro y hy j
  obtain ⟨x,hx⟩ := h.solve hc (fun k => if k = j then 1 else 0)
  calc
    y j = ∑ k, y k * act A x k := by simp [hx]
    _ = ∑ i, x i * act (fun k i => A i k) y i := by
      simp only [act, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _
    _ = 0 := by simp [hy]

theorem act_eval [DecidableEq I] (A : I → J → F) (i : I) (j : J) :
    act A (fun k => if k = i then 1 else 0) j = A i j := by
  simp [act]

theorem Free.nonzero {A : I → J → F} (h : Free A) (i : I) : ∃ j, A i j ≠ 0 := by
  classical
  by_contra! hn
  have ha := h (fun k => if k = i then 1 else 0) (fun j => (act_eval A i j).trans (hn j)) i
  simp at ha

variable {A : I → J → K} {a : I → J → ℂ}

theorem Red.act {x : I → K} {y : I → ℂ}
    (hm : ∀ i j, Red (A i j) (a i j)) (hx : ∀ i, Red (x i) (y i)) (j : J) :
    Red (act A x j) (act a y j) :=
  Red.total fun i => (hx i).mul (hm i j)

theorem Free.move (h : Free a) (hm : ∀ i j, Red (A i j) (a i j)) : Free A := by
  intro x hx i
  by_contra hi
  obtain ⟨k, _, y, hy, hr⟩ := Red.normalize x ⟨i, hi⟩
  have hb (j : J) : act a y j = 0 := by
    have hv := Red.act (x := fun t => x t / x k) hm hr j
    rw [act_div, hx, zero_div] at hv
    exact hv.unique Red.zero
  exact one_ne_zero (hy.symm.trans (h _ hb k))

theorem Free.reduce_zero (h : Free a) (hm : ∀ i j, Red (A i j) (a i j))
    (x : I → K) (hx : ∀ j, Red (act A x j) 0) (i : I) : Red (x i) 0 := by
  by_cases hi : x i = 0
  · rw [hi]
    exact Red.zero
  obtain ⟨k, hk, y, hy, hr⟩ := Red.normalize x ⟨i, hi⟩
  have hn : ∃ j, act a y j ≠ 0 := by
    by_contra! ht
    exact one_ne_zero (hy.symm.trans (h _ ht k))
  obtain ⟨j,hj⟩ := hn
  have hv := Red.act (x := fun t => x t / x k) hm hr j
  rw [act_div] at hv
  have ht := (hx j).div hv hj
  rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ (left_ne_zero_of_mul (by
    simpa only [div_eq_mul_inv] using hv.ne hj)), zero_div] at ht
  have hu := (hr i).mul ht
  rwa [div_mul_cancel₀ _ hk, mul_zero] at hu

theorem Free.reduce (h : Free a) (hm : ∀ i j, Red (A i j) (a i j))
    (x : I → K) (y : I → ℂ) (hx : ∀ j, Red (act A x j) (act a y j)) (i : I) :
    Red (x i) (y i) := by
  have ht (j : J) : Red (act A (x - fun k => lift (y k)) j) 0 := by
    rw [act_sub]
    simpa only [sub_self] using (hx j).sub (Red.act hm (fun k => Red.const (y k)) j)
  have hs := (h.reduce_zero hm _ ht i).add (Red.const (y i))
  rwa [Pi.sub_apply, sub_add_cancel, zero_add] at hs

end RankOneAddition
