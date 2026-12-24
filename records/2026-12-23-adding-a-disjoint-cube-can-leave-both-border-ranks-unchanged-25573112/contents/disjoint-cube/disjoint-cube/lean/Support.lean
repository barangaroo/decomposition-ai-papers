import Bridge
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.IntervalCases

/-!
# At least four active labels

A nonzero linear combination of H characters annihilates three consecutive
characters. If its support had size at most three, the corresponding
square Vandermonde matrix would be invertible.
-/
noncomputable section
namespace DisjointCube

def node := ch (-1)
theorem node_inj : Function.Injective node := by
  intro i j he
  have ht : i * (-1) = j * (-1) := ZMod.injective_stdAddChar he
  simpa using ht

theorem five_inj : Function.Injective (ch (-5)) := by
  intro i j he
  have ht : i * (-5) = j * (-5) := ZMod.injective_stdAddChar he
  calc
    i = (i * (-5)) * 23 := by rw [mul_assoc, show (-5:G)*23 = 1 by decide, mul_one]
    _ = j := by rw [ht, mul_assoc,show (-5:G)*23 = 1 by decide,mul_one]

theorem killed (r : H → ℂ) (i : B) : ∑ g, coef r g * pt i g = 0 := by
  simp only [coef,pt,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro h _
  have hn : freq h + b i ≠ 0 := fun hh => freq_avoid h i (eq_neg_of_add_eq_zero_left hh).symm
  have hu : (∑ g, ch (freq h) g * r h * ch (b i) g) =
      (∑ g, ch (freq h + b i) g) * r h := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by rw [ch_add]; ring
  rw [hu,ch_sum,ite_eq_right hn,zero_mul]

def low (i : Fin 3) : B := ![6,5,4] i
theorem low_eval (i : Fin 3) (g : G) :
    pt (low i) g = ch 25 g * node g ^ i.val := by
  fin_cases i
  · exact (by simp : ch 25 g = ch 25 g * node g ^ (0:ℕ))
  · change ch 24 g = ch 25 g * ch (-1) g ^ 1
    rw [pow_one,← ch_add]; rfl
  · change ch 23 g = ch 25 g * ch (-1) g ^ 2
    rw [sq,← ch_add,← ch_add]; rfl

def active (r : H → ℂ) := Finset.univ.filter (fun i => coef r i ≠ 0)
@[simp] theorem active_iff (r : H → ℂ) (g : G) : g ∈ active r ↔ coef r g ≠ 0 := by
  simp [active]

theorem four (r : H → ℂ) (g : G) (hg : coef r g ≠ 0) :
    4 ≤ (active r).card := by
  by_contra! ht
  let S := active r
  let n := Fintype.card S
  have hn : n < 4 := by rw [show n = S.card from Fintype.card_coe _]; exact ht
  let e : Fin n ≃ S := (Fintype.equivFin S).symm
  let f : Fin n → ℂ := fun j => node (e j).val
  let v : Fin n → ℂ := fun j => coef r (e j).val * ch 25 (e j).val
  have hf : Function.Injective f :=
    node_inj.comp (Subtype.val_injective.comp e.injective)
  have hv : v = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf
    intro i
    let l : Fin 3 := ⟨i.val,by omega⟩
    let a := fun t => coef r t * pt (low l) t
    calc
      _ = ∑ j, a (e j).val := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [a,v,f,low_eval,l,mul_assoc]
      _ = ∑ j : S, a j.val := e.sum_comp (fun j => a j.val)
      _ = ∑ t ∈ S, a t := (S.sum_subtype (fun _ => Iff.rfl) a).symm
      _ = ∑ t, a t := by
        refine Finset.sum_subset (Finset.subset_univ _) ?_
        intro t _ ht
        have hh : coef r t = 0 := not_ne_iff.mp (mt (active_iff r t).mpr ht)
        exact mul_eq_zero_of_left hh _
      _ = 0 := killed _ _
  obtain ⟨i,hi⟩ := e.surjective ⟨g,(active_iff r g).mpr hg⟩
  have hz : coef r (e i).val * ch 25 (e i).val = 0 := congrFun hv i
  rw [hi] at hz
  exact mul_ne_zero hg (ch_ne _ _) hz

end DisjointCube
