import Mathlib

/-! # Two finite arguments for tensor concision

The first result uses the sum of quotient ranks as a single integer-valued function.
The second result splits a vector in an independent family along a new direction.
-/

namespace Concision

variable {α : Type*} [DecidableEq α]

/-- The matroid-union cost for an aggregate rank function. -/
def cost (E : Finset α) (r : Finset α → ℤ) (S : Finset α) : ℤ :=
  ((E \ S).card : ℤ) + r S

/-- Every minimum satisfies the contracted Hall inequalities on its complement. -/
theorem contractedHall_of_minimum {E S : Finset α} {r : Finset α → ℤ} (hS : S ⊆ E)
    (hmin : ∀ T ⊆ E, cost E r S ≤ cost E r T) (H : Finset α) (hH : H ⊆ E \ S) :
    (H.card : ℤ) + r S ≤ r (S ∪ H) := by
  have hHE : H ⊆ E := fun x hx ↦ (Finset.mem_sdiff.mp (hH hx)).1
  have hu : S ∪ H ⊆ E := Finset.union_subset hS hHE
  have hd : Disjoint S H := Finset.disjoint_left.mpr fun x hx hy ↦
    (Finset.mem_sdiff.mp (hH hy)).2 hx
  have hc := hmin (S ∪ H) hu
  simp only [cost, Finset.card_sdiff_of_subset hS, Finset.card_sdiff_of_subset hu,
    Finset.card_union_of_disjoint hd] at hc
  have hcard := Finset.card_le_card hu
  rw [Finset.card_union_of_disjoint hd] at hcard
  omega

/-- Assume that the contracted Hall inequalities on a subset imply it is the whole ground set.
Then every proper subset has cost strictly above the total rank. -/
theorem strict_cost_of_contractedHall {E : Finset α} {r : Finset α → ℤ}
    (hfull : ∀ S ⊆ E, (∀ H ⊆ E \ S, (H.card : ℤ) + r S ≤ r (S ∪ H)) → S = E)
    (T : Finset α) (hT : T ⊆ E) (hne : T ≠ E) : r E < cost E r T := by
  have isFull (S : Finset α) (hs : S ⊆ E) (hm : ∀ U ⊆ E, cost E r S ≤ cost E r U) :
      S = E := hfull S hs (contractedHall_of_minimum hs hm)
  obtain ⟨S, hs, hm⟩ := E.powerset.exists_min_image (cost E r) ⟨E, by simp⟩
  have hmin : ∀ U ⊆ E, cost E r S ≤ cost E r U := fun U hu ↦ hm U (Finset.mem_powerset.mpr hu)
  obtain rfl := isFull S (Finset.mem_powerset.mp hs) hmin
  have hcost : cost S r S = r S := by simp [cost]
  by_contra! hc
  exact hne (isFull T hT fun U hu ↦ hc.trans (hcost ▸ hmin U hu))

#print axioms contractedHall_of_minimum
#print axioms strict_cost_of_contractedHall

variable {K V W ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]
  [AddCommGroup W] [Module K W]

/-- Replace the distinguished old vector by the two pieces of its split. -/
def splitFamily (v : Option ι → V) (z : V) (i : Option (Option ι)) : V :=
  i.casesOn' z (fun j ↦ j.casesOn' (v none - z) (fun k ↦ v (some k)))

theorem splitFamily_independent {v : Option ι → V} (hv : LinearIndependent K v)
    {z : V} (hz : z ∉ Submodule.span K (Set.range v)) :
    LinearIndependent K (splitFamily v z) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro g hg
  let c (i : Option (Option ι)) : K :=
    i.casesOn' (g none - g (some none)) (fun j ↦ g (some j))
  have hc : ∑ i, c i • i.casesOn' z v = 0 := by
    simpa [Fintype.sum_option, c, splitFamily, Option.casesOn', smul_sub, sub_smul,
      sub_eq_add_neg, add_smul, neg_smul, add_assoc, add_comm, add_left_comm] using hg
  have hzero := Fintype.linearIndependent_iff.mp (hv.option hz) c hc
  have he := hzero none
  have hs := hzero (some none)
  intro i
  cases i with
  | none => simpa [c, Option.casesOn', show g (some none) = 0 from hs] using he
  | some j => exact hzero (some j)

/-- The two pieces retain the sum of the original family. -/
theorem sum_splitFamily (v : Option ι → V) (z : V) :
    ∑ i, splitFamily v z i = ∑ i, v i := by
  simp [Fintype.sum_option, splitFamily, Option.casesOn', sub_eq_add_neg, add_comm, add_assoc]

omit [Fintype ι] in
/-- Splitting enlarges the span of the chosen mode by precisely the new direction. -/
theorem span_splitFamily (a : Option ι → V) (z : V) :
    Submodule.span K (Set.range (splitFamily a z)) =
      Submodule.span K (Set.range a) ⊔ Submodule.span K {z} := by
  have hz : z ∈ Submodule.span K (Set.range (splitFamily a z)) :=
    Submodule.subset_span ⟨none, rfl⟩
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hv (j) : a j ∈ Submodule.span K (Set.range a) ⊔ Submodule.span K {z} :=
      (show Submodule.span K (Set.range a) ≤ _ from le_sup_left) (Submodule.subset_span ⟨j, rfl⟩)
    have hz' : z ∈ Submodule.span K (Set.range a) ⊔ Submodule.span K {z} :=
      (show Submodule.span K {z} ≤ _ from le_sup_right) (Submodule.subset_span (by simp))
    rcases i with _ | j
    · exact hz'
    rcases j with _ | k
    · exact sub_mem (hv none) hz'
    · exact hv (some k)
  · apply sup_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      rcases j with _ | k
      · have hd : a none - z ∈ Submodule.span K (Set.range (splitFamily a z)) :=
          Submodule.subset_span ⟨some none, rfl⟩
        simpa using add_mem hd hz
      · exact Submodule.subset_span ⟨some (some k), rfl⟩
    · simpa using hz

open scoped TensorProduct

/-- A split in a new first-factor direction preserves independence of pure tensors.
The second factor can itself be the grouped tensor product of the remaining modes. -/
theorem split_tensor_independent (a : Option ι → V) (p : Option ι → W)
    (hi : LinearIndependent K (fun i ↦ a i ⊗ₜ[K] p i))
    (U : Submodule K V) (ha : ∀ i, a i ∈ U) {z : V} (hz : z ∉ U) :
    LinearIndependent K (fun i : Option (Option ι) ↦
      i.casesOn' (z ⊗ₜ[K] p none) (fun j ↦
        j.casesOn' ((a none - z) ⊗ₜ[K] p none) (fun k ↦ a (some k) ⊗ₜ[K] p (some k)))) := by
  have hp : p none ≠ 0 := by
    intro h
    exact hi.ne_zero none (by simp [h])
  obtain ⟨d, hd⟩ := Module.Projective.exists_dual_eq_one K hp
  let L := (TensorProduct.rid K V).toLinearMap.comp (TensorProduct.map LinearMap.id d)
  have hL : Submodule.span K (Set.range (fun i ↦ a i ⊗ₜ[K] p i)) ≤ U.comap L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change L (a i ⊗ₜ[K] p i) ∈ U
    simpa [L] using U.smul_mem (d (p i)) (ha i)
  have hnew : z ⊗ₜ[K] p none ∉ Submodule.span K (Set.range (fun i ↦ a i ⊗ₜ[K] p i)) := by
    intro h
    have hh : L (z ⊗ₜ[K] p none) ∈ U := hL h
    exact hz (by simpa [L, hd] using hh)
  simp only [TensorProduct.sub_tmul]
  exact splitFamily_independent hi hnew

#print axioms splitFamily_independent
#print axioms sum_splitFamily
#print axioms span_splitFamily
#print axioms split_tensor_independent

end Concision
