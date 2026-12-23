import LimitLaw

/-!
# Main statements with rank defined as the least length

All ranks here are complex border ranks. The theorems use ordinary
finite products and entrywise closure in the usual topology.
-/

noncomputable section
namespace RankOneAddition
open Filter Topology

variable {A C E : Type} [Fintype A] [Fintype C] [Fintype E]

theorem br_attained (s : Three A C E) : eq3 s (br s) := by
  classical
  have hs : s ∈ sums3 (A × C × E) := by
    refine ⟨fun i p => if p.1 = i then s i p.2 else 0,
      fun p j => if p.2.1 = j then 1 else 0,fun p k => if p.2.2 = k then 1 else 0,
      fun i p => ?_⟩
    rw [Finset.sum_eq_single (i,p)]
    · simp
    · rintro ⟨a,c,e⟩ _ hn
      by_cases ha : a = i
      · by_cases hc : c = p.1
        · have he : e ≠ p.2 := fun h => hn (by rw [ha,hc,h])
          simp [he]
        · simp [hc]
      · simp [ha]
    · simp
  have ht : le3 s (Fintype.card (A × C × E)) :=
    subset_closure (reindex3 (Fintype.equivFin _).symm hs)
  have hn : {m | le3 s m}.Nonempty := ⟨_,ht⟩
  exact ⟨Nat.sInf_mem hn,fun n h => Nat.sInf_le h⟩

theorem br_single : br T = 28 ∧ br (withScalar T) = 28 :=
  ⟨br_eq smaller_exact,br_eq theorem_one.2.2.2.2.2⟩

theorem strictly_subadditive (s : Three A C E) (hne : s ≠ 0) :
    br (sum3 T s) < br T + br s := by
  have ht := universal_partner hne (br s) (br_attained s)
  rw [br_single.1]
  exact lt_of_le_of_lt (Nat.sInf_le ht.1) ht.2

theorem partner_formula (s : Three A C E) (hne : s ≠ 0) (k : ℕ) (hk : 0 < k) :
    br (copies s k) ≤ 27*k + br s ∧ 27*k + br s < k * br T + br s ∧
    (flat s = br s → br (copies s k) = 27*k + br s) := by
  have ht := copies_partner s hne (br s) (br_attained s) k hk
  exact ⟨Nat.sInf_le ht.1,by rw [br_single.1,mul_comm k]; exact ht.2,
    fun h => br_eq (copies_flat s hne _ (br_attained s) h k)⟩

theorem diagonal_formula (k n : ℕ) (hn : 0 < n) :
    br (copies (diagT n) k) = 27*k+n := br_eq (diag_copies k n hn)

end RankOneAddition
