import Locus

/-!
# The projective products are simple

In the affine chart of b, a tangent must vanish first on old coordinates.
To see it vanishes on new coordinates, compare a singleton label and a
two-letter label in the same slice. This test works even at a point with a
single nonzero letter.
-/

noncomputable section
namespace DisjointPowers
open Finset Function
variable {d : ℕ} {v : Factors d ℂ} {S : Lab d} {b : B d}

def point (S : Lab d) : Factors d ℂ := fun _ => pt S

theorem deriv_test (hb : b ∈ S.val) (hv : ∀ i, v i (.inl b) = 0) (c : B d)
    (A : Finset (D d)) :
    deriv (point S) v (test b c A) =
    ∑ i ∈ A, v i (.inl c) * ∏ _j ∈ A.erase i, pt S (.inl c) := by
  rw [deriv, ← sum_subset (subset_univ A) (fun i _ hi => by simp [test,hi,hv])]
  refine sum_congr rfl fun i hi => ?_
  rw [show test b c A i = .inl c by simp [test,hi]]
  congr 1
  rw [← prod_subset (erase_subset_erase i (subset_univ A)) (fun j hj hA => ?_)]
  · exact prod_congr rfl fun j hj => by simp [point,test,(mem_erase.mp hj).2]
  · have hn : j ∉ A := fun h => hA (mem_erase.mpr ⟨(mem_erase.mp hj).1,h⟩)
    simp [point,test,hn,pt,hb]

theorem tangent_old (hd : 4 ≤ d) (hb : b ∈ S.val) (hv : ∀ i, v i (.inl b) = 0)
    (h : Allowed (deriv (point S) v)) (i : D d) (c : B d) : v i (.inl c) = 0 := by
  obtain ⟨j,hj⟩ := other hd i
  have he := h.equal hd b c i j
  simp [deriv_test hb hv] at he
  have hh := h.compare hd b c i j
  have e1 : ({i,j} : Finset (D d)).erase i = {j} := by simp [hj.symm]
  have e2 : ({i,j} : Finset (D d)).erase j = {i} := by rw [pair_comm]; simp [hj]
  rw [deriv_test hb hv, deriv_test hb hv, sum_pair hj.symm,e1,e2] at hh
  by_cases hc : c ∈ S.val
  · simp [pt,hc,← he] at hh
    exact hh
  simpa [pt,hc] using hh

theorem star_act (hd : 4 ≤ d) (e j : D d) (he : e ≠ j) (a : B d) (z : H d)
    (y : Side d → ℂ) :
    act (slice e) y (singleZ a j z) =
      ∑ x, if insert x {a} = z.val then y (.inl x) else 0 := by
  rw [act,Fintype.sum_sum_type]
  have hh : ∀ h : H d, slice e (.inr h) (singleZ a j z) = 0 := by
    intro h
    exact T_two (a := z) he (update_self _ _ _) (by simp [singleZ,he.symm])
  simp only [hh,mul_zero,sum_const_zero,add_zero,T_star hd e j he,mul_ite,mul_one]

theorem star_pair (hd : 4 ≤ d) (e j : D d) (he : e ≠ j) (a c : B d) (z : H d)
    (hz : z.val = insert c {a}) (y : Side d → ℂ) :
    act (slice e) y (singleZ a j z) = y (.inl c) := by
  rw [star_act hd e j he, hz]
  have eq (x : B d) : insert x ({a} : Finset (B d)) = insert c {a} ↔ x = c := by
    by_cases hx : x = a
    · subst x; rw [@eq_comm _ (insert a ({a} : Finset (B d)))]; simp [@eq_comm _ a c]
    exact insert_inj (by simpa using hx)
  simp [eq]

theorem deriv_mark {p : Word d} {j : D d} {z : H d} (hj : p j = .inr z) :
    deriv (point S) v p = v j (.inr z) * ∏ i ∈ univ.erase j, pt S (p i) := by
  rw [deriv,sum_eq_single_of_mem j (mem_univ _) (fun i _ hi => ?_),hj]
  · rfl
  · have hz : (∏ l ∈ univ.erase i, point S l (p l)) = 0 :=
      prod_eq_zero (mem_erase.mpr ⟨hi.symm,mem_univ _⟩) (by simp [point,pt,hj])
    rw [hz,mul_zero]

theorem deriv_star (hb : b ∈ S.val) (j : D d) (z : H d) (v : Factors d ℂ) :
    deriv (point S) v (singleZ b j z) = v j (.inr z) := by
  rw [deriv_mark (show singleZ b j z j = .inr z from update_self _ _ _),
      prod_eq_one (fun i hi => by simp [singleZ,mono,(mem_erase.mp hi).1,pt,hb]), mul_one]

theorem tangent_new (hd : 4 ≤ d) (hb : b ∈ S.val)
    (h : Allowed (deriv (point S) v)) (j : D d) (z : H d) : v j (.inr z) = 0 := by
  obtain ⟨e,he⟩ := other hd j
  obtain ⟨y,hy⟩ := h e (.inl b)
  have at_b (a : H d) : v j (.inr a) = act (slice e) y (singleZ b j a) := by
    have hf := hy (singleZ b j a)
    have h0 : singleZ b j a e = .inl b := by simp [singleZ,mono,he]
    rw [update_eq_self_iff.mpr h0.symm,deriv_star hb] at hf
    exact hf
  have test_pair (a c : B d) (w : H d) (hw : w.val = insert c {a})
      (hv : v j (.inr w) = 0) : y (.inl c) = 0 := by
    have ht := hy (singleZ a j w)
    have hp : update (singleZ a j w) e (.inl b) j = .inr w := by
      simp [he.symm,singleZ]
    rw [deriv_mark hp,hv,zero_mul,star_pair hd e j he a c w hw] at ht
    exact ht.symm
  have hyc (c : B d) (hc : c ≠ b) : y (.inl c) = 0 := by
    apply test_pair c c (singletonH hd c) (by simp [singletonH])
    rw [at_b,star_act hd e j he]
    exact sum_eq_zero fun x _ => ite_eq_right fun hx => hc (by
      have ht : b ∈ (singletonH hd c).val := hx ▸ (show b ∈ insert x {b} by simp)
      simpa [singletonH,eq_comm] using ht)
  have hyb : y (.inl b) = 0 := by
    obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card
      (s := {b}) (t := univ) (by simp; omega)
    apply test_pair a b (pairH hd a b) (by simp [pairH,pair_comm])
    rw [at_b,star_pair hd e j he b a _ rfl]
    exact hyc _ (by simpa using ha)
  have hy0 (c : B d) : y (.inl c) = 0 := by
    by_cases heq : c = b
    · exact heq.symm ▸ hyb
    exact hyc c heq
  rw [at_b,star_act hd e j he]
  simp [hy0]

theorem tangent_zero (hd : 4 ≤ d) (hb : b ∈ S.val) (hv : ∀ i, v i (.inl b) = 0)
    (h : Allowed (deriv (point S) v)) : ∀ i a, v i a = 0 := by
  rintro i (c|z)
  · exact tangent_old hd hb hv h i c
  exact tangent_new hd hb h i z

end DisjointPowers
