import Products

/-!
# Which products can occur?

A slice in each collapsed slot still has all the symmetries in the other
slots. On old tuples every such slice sees only the set of letters. Thus
in a unit chart its product entries are Boolean.
-/

noncomputable section
namespace DisjointPowers
open Finset Function
variable {d : ℕ} {w : Word d → ℂ} {u : Factors d ℂ}

def first (hd : 4 ≤ d) : D d := ⟨0, by omega⟩

theorem Allowed.row (hw : Allowed w) (e : D d) (a : Side d) :
    ∃ y, ∀ p, p e = a → w p = act (slice e) y p := by
  obtain ⟨y,hy⟩ := hw e a
  refine ⟨y,fun p hp => ?_⟩
  simpa only [← hp,update_eq_self] using hy p

theorem Allowed.swap (hw : Allowed w) (hd : 4 ≤ d) (p : Word d) (i j : D d) :
    w (p ∘ Equiv.swap i j) = w p := by
  obtain ⟨e,he,hf⟩ := third hd i j
  let σ := Equiv.swap i j
  have fix : σ e = e := Equiv.swap_apply_of_ne_of_ne he hf
  obtain ⟨y,hy⟩ := hw.row e (p e)
  rw [hy p rfl,hy (p ∘ σ) (by simp only [comp_apply,fix])]
  refine sum_congr rfl fun a _ => ?_
  have h := update_comp_eq_of_injective p σ.injective e a
  rw [fix] at h
  simp only [slice,← h,T_symm]

theorem Allowed.live (hw : Allowed (box u)) (hd : 4 ≤ d)
    (hn : ∀ i, ∃ a, u i a ≠ 0) (i j : D d) (a : Side d) (hi : u i a ≠ 0) :
    u j a ≠ 0 := by
  choose p hp using hn
  let r := update p i a
  have hr : box u r ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro t _
    by_cases h : t = i
    · simpa [r,h] using hi
    simpa [r,h] using hp t
  rw [← hw.swap hd r i j] at hr
  simpa [r] using prod_ne_zero_iff.mp hr j (mem_univ _)

theorem Allowed.no_new (hw : Allowed (box u)) (hd : 4 ≤ d)
    (hn : ∀ i, ∃ a, u i a ≠ 0) (i : D d) (h : H d) :
    u i (.inr h) = 0 := by
  by_contra hi
  let p : Word d := fun _ => .inr h
  have hp : box u p ≠ 0 := prod_ne_zero_iff.mpr fun j _ => hw.live hd hn i j _ hi
  obtain ⟨j,hj⟩ := other hd i
  obtain ⟨e,he,hf⟩ := third hd i j
  obtain ⟨y,hy⟩ := hw.row e (p e)
  apply hp
  rw [hy p rfl]
  refine sum_eq_zero fun a _ => mul_eq_zero_of_right _ ?_
  exact T_two (h := h) (a := h) hj (update_of_ne hf.symm _ _) (update_of_ne he.symm _ _)

theorem Allowed.chart (hw : Allowed (box u)) (hd : 4 ≤ d)
    (hn : ∀ i, ∃ a, u i a ≠ 0) : ∃ b, ∀ i, u i (.inl b) ≠ 0 := by
  obtain ⟨a,ha⟩ := hn (first hd)
  cases a with
  | inl b => exact ⟨b, fun i => hw.live hd hn _ i _ ha⟩
  | inr h => exact (ha (hw.no_new hd hn _ h)).elim

/-- Test one or two entries against copies of the unit coordinate. -/
def test (b c : B d) (A : Finset (D d)) : Word d :=
  fun t => .inl (if t ∈ A then c else b)

theorem test_slice (b c : B d) (A : Finset (D d)) (e i j : D d)
    (hi : i ∈ A) (hj : j ∉ A) (he : e ∉ A) (hne : j ≠ e) (z : H d) :
    slice e (.inr z) (test b c A) = if insert c {b} = z.val then 1 else 0 := by
  let f (t : D d) := if t ∈ A then c else b
  have eq : (univ.erase e).image f = insert c {b} := by
    ext x
    rw [mem_image,mem_insert,mem_singleton]
    constructor
    · rintro ⟨l,_,rfl⟩
      unfold f; split <;> simp
    · rintro (rfl|rfl)
      · refine ⟨i,?_,by simp [f,hi]⟩
        exact mem_erase.mpr ⟨fun h => he (h ▸ hi),mem_univ _⟩
      · exact ⟨j,by simp [hne],by simp [f,hj]⟩
  have ht := T_mark e f z
  rw [eq] at ht
  exact ht

theorem slice_old (b c x : B d) (A : Finset (D d)) (e : D d) :
    slice e (.inl x) (test b c A) = 0 := by
  apply T_old
  intro i
  by_cases he : i = e
  · exact ⟨x,by simp [he]⟩
  exact ⟨_,update_of_ne he _ _⟩

theorem Allowed.compare (hw : Allowed w) (hd : 4 ≤ d) (b c : B d) (i j : D d) :
    w (test b c {i}) = w (test b c {i,j}) := by
  obtain ⟨e,he,hf⟩ := third hd i j
  obtain ⟨k,hk,hl,hm⟩ := fourth hd i j e
  obtain ⟨y,hy⟩ := hw.row e (.inl b)
  rw [hy _ (by simp [test,he]),hy (test b c {i,j}) (by simp [test,he,hf])]
  refine sum_congr rfl fun a _ => ?_
  cases a with
  | inl x => simp only [slice_old]
  | inr z =>
    rw [test_slice b c {i} e i k (by simp) (by simp [hk]) (by simp [he]) hm,
        test_slice b c {i,j} e i k (by simp) (by simp [hk,hl]) (by simp [he,hf]) hm]

theorem Allowed.equal (hw : Allowed w) (hd : 4 ≤ d) (b c : B d) (i j : D d) :
    w (test b c {i}) = w (test b c {j}) := by
  rw [hw.compare hd b c i j,hw.compare hd b c j i,pair_comm]

theorem box_test {b : B d} (hb : ∀ i, u i (.inl b) = 1) (c : B d)
    (A : Finset (D d)) : box u (test b c A) = ∏ i ∈ A, u i (.inl c) := by
  rw [box,← prod_subset (subset_univ A) (fun i _ h => by simp [test,h,hb])]
  exact prod_congr rfl fun i hi => by simp [test,hi]

def pt (S : Lab d) : Side d → ℂ
  | .inl b => if b ∈ S.val then 1 else 0
  | .inr _ => 0

theorem Allowed.classify (hw : Allowed (box u)) (hd : 4 ≤ d) (b : B d)
    (hb : ∀ i, u i (.inl b) = 1) : ∃ S : Lab d, ∀ i a, u i a = pt S a := by
  have hn (i : D d) : ∃ a, u i a ≠ 0 := ⟨.inl b,by simp [hb]⟩
  have same (i j : D d) (c : B d) : u i (.inl c) = u j (.inl c) := by
    simpa only [box_test hb,prod_singleton] using hw.equal hd b c i j
  have bit (i : D d) (c : B d) (h : u i (.inl c) ≠ 0) : u i (.inl c) = 1 := by
    obtain ⟨j,hj⟩ := other hd i
    have he := hw.compare hd b c i j
    rw [box_test hb,box_test hb,prod_singleton,prod_pair hj.symm,same j i c] at he
    exact mul_left_cancel₀ h (he.symm.trans (mul_one _).symm)
  let S := univ.filter fun c => u (first hd) (.inl c) ≠ 0
  refine ⟨⟨S,⟨b,by simp [S,hb]⟩⟩,?_⟩
  rintro i (c|z)
  · rw [same i (first hd) c]
    by_cases h : u (first hd) (.inl c) = 0
    · simp [pt,S,h]
    · simp [pt,S,bit _ _ h]
  exact hw.no_new hd hn i z

end DisjointPowers
