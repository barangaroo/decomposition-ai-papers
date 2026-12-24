import Border

/-!
# An explicit degeneration

The signed coefficient of a nonempty subset S is (-1)^(|S|+1).
Old letters have order zero, the new scalar has order one, and a mask
has order d. Inclusion-exclusion leaves exactly the prescribed entries.
-/

noncomputable section
namespace DisjointPowers
open Finset Function Filter Topology
variable {d : ℕ}

def mask (S : Lab d) (h : H d) : ℂ := if S.val ⊆ h.val then wt h.val else 0

def vec (t : ℂ) (S : Lab d) : Big d → ℂ
  | none => t
  | some (.inl b) => if b ∈ S.val then 1 else 0
  | some (.inr h) => t ^ d * mask S h

def path (t : ℂ) (p : D d → Big d) : ℂ :=
  (∑ S : Lab d, wt S.val * ∏ i, vec t S (p i)) / t ^ d

theorem vec_cont (S : Lab d) (x : Big d) : Continuous (fun t => vec t S x) := by
  rcases x with _|b|h
  · exact continuous_id
  · exact continuous_const
  exact (continuous_id.pow d).mul continuous_const

theorem moment (A : Finset (B d)) (ha : A.Nonempty) (hc : A.card ≤ d) :
    (∑ S : Lab d, if A ⊆ S.val then wt S.val else 0) = 0 := by
  have he : A ≠ univ := fun e => by simp [e] at hc
  simpa [he] using interval' A univ ha

theorem has_no_mask (hd : 4 ≤ d) (p : D d → Big d)
    (hn : ¬∃ i h, p i = some (.inr h)) (t : ℂ) (ht : t ≠ 0) : path t p = plus p := by
  by_cases h : ∀ i, p i = none
  · rw [plus_none hd p h,path]
    simp only [h,vec,prod_const,card_univ,Fintype.card_fin,← sum_mul,total_weight,one_mul]
    exact div_self (pow_ne_zero d ht)
  have ex (i : D d) : ∃ b : B d, p i = none ∨ p i = some (.inl b) := by
    rcases hi : p i with _|b|z
    · exact ⟨0,Or.inl rfl⟩
    · exact ⟨b,Or.inr rfl⟩
    exact (hn ⟨i,z,hi⟩).elim
  choose f hf using ex
  let I := univ.filter fun i => p i ≠ none
  let A := I.image f
  have hA : A.Nonempty := by
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact image_nonempty.mpr ⟨i,by simp [I,hi]⟩
  have hcA : A.card ≤ d := card_image_le.trans
    ((card_le_univ I).trans (by rw [Fintype.card_fin]))
  have hp : plus p = 0 := by
    by_cases he : ∃ i, p i = none
    · exact plus_mixed p he (not_forall.mp h)
    rw [plus,ite_eq_right he]
    apply T_old
    exact fun i => ⟨f i,by simp [(hf i).resolve_left (fun hi => he ⟨i,hi⟩)]⟩
  let a (i : D d) : ℂ := if p i = none then t else 1
  have calcprod (S : Lab d) :
      (∏ i, vec t S (p i)) = if A ⊆ S.val then ∏ i, a i else 0 := by
    by_cases hs : A ⊆ S.val
    · rw [ite_eq_left hs]
      refine prod_congr rfl fun i _ => ?_
      rcases hf i with hi|hi
      · simp [a,hi,vec]
      · have hb : f i ∈ S.val := hs (mem_image_of_mem f (by simp [I,hi]))
        simp [a,hi,vec,hb]
    rw [ite_eq_right hs]
    obtain ⟨b,hb,hb'⟩ := not_subset.mp hs
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    exact prod_eq_zero (mem_univ i) (by simp [(hf i).resolve_left (mem_filter.mp hi).2,vec,hb'])
  rw [hp,path]
  have hs : (∑ S : Lab d, wt S.val * ∏ i, vec t S (p i)) =
      (∑ S : Lab d, if A ⊆ S.val then wt S.val else 0) * ∏ i, a i := by
    simp only [calcprod,mul_ite,mul_zero,sum_mul,ite_mul,zero_mul]
  rw [hs,moment A hA hcA,zero_mul,zero_div]

def lead (p : D d → Big d) (j : D d) (h : H d) (t : ℂ) :=
  ∑ S : Lab d, wt S.val * mask S h * ∏ i ∈ univ.erase j, vec t S (p i)

theorem lead_cont (p : D d → Big d) (j : D d) (h : H d) : Continuous (lead p j h) :=
  continuous_finsetSum _ fun _ _ =>
    continuous_const.mul (continuous_finsetProd _ fun _ _ => vec_cont _ _)

theorem lead_path (p : D d → Big d) {j : D d} {h : H d} (hj : p j = some (.inr h))
    (t : ℂ) (ht : t ≠ 0) : path t p = lead p j h t := by
  rw [path,div_eq_iff (pow_ne_zero d ht),lead,sum_mul]
  refine sum_congr rfl fun S _ => ?_
  rw [← mul_prod_erase _ _ (mem_univ j),hj,vec]
  ring

theorem lead_old (hd : 4 ≤ d) (p : D d → Big d) {j : D d} {h : H d}
    (hj : p j = some (.inr h)) (ho : ∀ i, i ≠ j → ∃ b, p i = some (.inl b)) :
    lead p j h 0 = plus p := by
  have ex (i : D d) : ∃ b, i ≠ j → p i = some (.inl b) := by
    by_cases he : i = j
    · exact ⟨0,fun hi => (hi he).elim⟩
    obtain ⟨b,hb⟩ := ho i he
    exact ⟨b,fun _ => hb⟩
  choose f hf using ex
  let A := (univ.erase j).image f
  have ha : A.Nonempty := by
    obtain ⟨i,hi⟩ := other hd j
    exact image_nonempty.mpr ⟨i,by simp [hi]⟩
  have hplus : plus p = if A = h.val then 1 else 0 := by
    have e : p = some ∘ update (old f) j (.inr h) := by
      funext i
      by_cases hi : i = j
      · simp [hi,hj]
      simp [hi,hf i hi,old]
    rw [e,plus_old]
    exact T_mark j f h
  have calcprod (S : Lab d) :
      (∏ i ∈ univ.erase j, vec 0 S (p i)) = if A ⊆ S.val then 1 else 0 := by
    have e := prod_congr (s₂ := univ.erase j) rfl (f := fun i => vec 0 S (p i))
      (g := fun i => if f i ∈ S.val then (1:ℂ) else 0)
      (fun i hi => by rw [hf i (mem_erase.mp hi).1,vec])
    rw [e,prod_boole]
    simp only [A,image_subset_iff]
    split <;> simp_all only [↓reduceIte]
  have hs : lead p j h 0 =
      (∑ S : Lab d, if A ⊆ S.val ∧ S.val ⊆ h.val then wt S.val else 0) * wt h.val := by
    rw [lead,sum_mul]
    refine sum_congr rfl fun S _ => ?_
    by_cases hA : A ⊆ S.val <;> by_cases hS : S.val ⊆ h.val <;>
      simp [mask,hA,hS,calcprod]
  rw [hs,interval' _ _ ha,hplus]
  split
  · exact wt_sq _
  · exact zero_mul _

theorem lead_other (hd : 4 ≤ d) (p : D d → Big d) {j : D d} {h : H d}
    (hj : p j = some (.inr h)) (ho : ¬∀ i, i ≠ j → ∃ b, p i = some (.inl b)) :
    lead p j h 0 = plus p := by
  push Not at ho
  obtain ⟨i,hi,hn⟩ := ho
  have hz (S : Lab d) : vec 0 S (p i) = 0 := by
    rcases he : p i with _|b|a
    · rfl
    · exact (hn b he).elim
    simp [vec,zero_pow (show d ≠ 0 by omega)]
  have h0 : plus p = 0 := by
    by_cases he : ∃ i, p i = none
    · exact plus_mixed p he ⟨j,by simp [hj]⟩
    rw [plus,ite_eq_right he]
    rcases hpi : p i with _|b|a
    · exact (he ⟨i,hpi⟩).elim
    · exact (hn b hpi).elim
    exact T_two (h := a) (a := h) hi (by simp [hpi]) (by simp [hj])
  rw [h0]
  exact sum_eq_zero fun S _ => mul_eq_zero_of_right _
    (prod_eq_zero (mem_erase.mpr ⟨hi,mem_univ _⟩) (hz S))

theorem path_limit (hd : 4 ≤ d) :
    Tendsto (path (d := d)) (𝓝[≠] (0:ℂ)) (𝓝 plus) := by
  apply tendsto_pi_nhds.mpr
  intro p
  by_cases hx : ∃ j h, p j = some (.inr h)
  · obtain ⟨j,h,hj⟩ := hx
    have h0 : lead p j h 0 = plus p := by
      by_cases ho : ∀ i, i ≠ j → ∃ b, p i = some (.inl b)
      · exact lead_old hd p hj ho
      exact lead_other hd p hj ho
    rw [← h0]
    refine ((lead_cont p j h).tendsto 0 |>.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (lead_path p hj t ht).symm
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (has_no_mask hd p hx t ht).symm

end DisjointPowers
