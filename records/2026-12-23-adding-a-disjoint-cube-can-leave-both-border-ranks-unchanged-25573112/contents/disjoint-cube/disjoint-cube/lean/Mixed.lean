import Adjust

/-!
# Limits of the mixed entries

Lift seven dual tests to weights annihilating 21 chosen moving entries.
Divide by the largest mixed pivot. The limit of the resulting seven by
seven matrix is nonzero. A single right row will absorb the one remaining
uncontrolled direction, the constant Fourier mode.
-/

noncomputable section
namespace DisjointCube

variable {P : Puncture} {L D : Factors}

def Weight (P : Puncture) (L D : Factors) (i : B) (w : Slot → K) :=
  (∀ j, Red (w j) (P.ann i j)) ∧ ∀ h, act (prod L D) w (pivot (right h)) = 0

theorem make_weight (hl : Aligned P L) (hd : Aligned P D)
    (i : B) : ∃ w, Weight P L D i w := by
  let A := fun h j => prod L D j (pivot (right h))
  have hA (h j) : Red (A h j) (P.row (freq h) j) := by
    rw [← freq_pair,P.row_add]
    exact (hl.1 _ j).mul (hd.1 _ j)
  exact lifted_annihilator (A := A) hA P.dual_h (P.ann i) (P.kills i)

theorem detect (h : Rep T (prod L D)) (i : B) {w : Slot → K} (hw : Weight P L D i w) :
    ∃ k, act (prod L D) w (pivot (left k)) ≠ 0 := by
  by_contra! hz
  obtain ⟨j,hj⟩ := P.ann_nonzero i
  have hwj := (hw.1 j).ne hj
  let v := act (prod L D) w
  have hn : ∃ p, v p ≠ 0 := by
    by_contra! he
    exact hwj (h.free piv rfl w he j)
  obtain ⟨p,_,m,hm,hr⟩ := Red.normalize v hn
  have hg := h.graph piv rfl (fun j => w j / v p) (fun _ => 0) (by
    rintro (k|k)
    · erw [act_div,hz,zero_div]; exact Red.zero
    · erw [act_div,hw.2,zero_div]; exact Red.zero) p
  rw [act_div] at hg
  have he := (hr p).unique hg
  simp [act] at he
  exact one_ne_zero (hm.symm.trans he)

abbrev Tests := B → Slot → K
def Mixed (L D : Factors) (w : Tests) (s : K) (A : B → B → ℂ) :=
  ∀ i j q, Red (act (prod L D) (w i) (left j,right q) / s) (mix (A i) j q)

theorem mixed_limit (h : Rep T (prod L D)) (hl : Aligned P L) (hd : Aligned P D) :
    ∃ (w : Tests) (s : K) (A : B → B → ℂ),
     (∀ i, Weight P L D i (w i)) ∧ Mixed L D w s A ∧ ∃ i j, A i j ≠ 0 := by
  choose w hw using make_weight hl hd
  let a := fun p : B × B => act (prod L D) (w p.1) (pivot (left p.2))
  obtain ⟨k,hk⟩ := detect h 0 (hw 0)
  obtain ⟨⟨i,j⟩,_,f,hf,hr⟩ := Red.normalize a ⟨(0,k),hk⟩
  let s := a (i,j)
  let A : B → B → ℂ := fun x y => f (x,y)
  refine ⟨w,s,A,hw,?_,i,j,fun hh => one_ne_zero (hf.symm.trans hh)⟩
  intro x y q
  let z : Side → ℂ := Sum.elim (A x) (fun _ => 0)
  have hp (l) : Red (act (prod L D) (fun k => w x k / s) (pivot l)) (z l) := by
    rw [act_div]
    cases l with
    | inl b => exact hr (x,b)
    | inr b => erw [(hw x).2,zero_div]; exact Red.zero
  have ht := h.graph piv rfl _ z hp (left y,right q)
  rw [act_div,lrval] at ht
  exact ht

/-- Remove one output direction at a bounded cost, even if the
functional is zero at every component. -/
theorem ratios (f : H → K) :
    ∃ (p : H) (c : H → K) (r : H → ℂ), (∀ i, Red (c i) (r i)) ∧
      ∀ i, f i = c i * f p := by
  by_cases h : ∃ i, f i ≠ 0
  · obtain ⟨p,hp,r,_,hr⟩ := Red.normalize f h
    exact ⟨p,fun i => f i / f p,r,hr,fun i => (div_mul_cancel₀ _ hp).symm⟩
  push Not at h
  exact ⟨0,fun _ => 0,fun _ => 0,fun _ => Red.zero,by simp [h]⟩

def linearForm {F : Type} [Field F] (w : B → Slot → F) (a : B → Slot → F)
    (v : Slot → F) (i j : B) := dot (w i) (a j * v)

theorem redForm {w : Tests} {v : Slot → K} {y : Slot → ℂ}
    (hw : ∀ i, Weight P L D i (w i)) (hl : Aligned P L)
    (hy : ∀ j, Red (v j) (y j)) (i j : B) :
    Red (linearForm w (oldRows L) v i j)
      (linearForm P.ann (fun k => P.row (b k)) y i j) :=
  Red.dot (hw i).1 (fun k => (hl.1 j k).mul (hy k))

theorem form_div {w : Tests} (v : Slot → K) (s : K) (i j : B) :
    linearForm w (oldRows L) (fun k => v k / s) i j =
      linearForm w (oldRows L) v i j / s := by
  simp only [linearForm,dot,Pi.mul_apply,mul_div_assoc',← Finset.sum_div]

theorem finite_row {w : Tests} (hw : ∀ i, Weight P L D i (w i)) (hl : Aligned P L)
    (v : Slot → K) (e : B → B → ℂ)
    (hb : ∀ k, dot (lifts (P.tb k)) v = 0)
    (hc : dot (lifts P.tc) v = 0)
    (he : ∀ i j, Red (linearForm w (oldRows L) v i j) (e i j)) :
    ∃ y : Slot → ℂ, ∀ i, Red (v i) (y i) := by
  by_cases hv : ∃ i, v i ≠ 0
  swap
  · push Not at hv
    exact ⟨fun _ => 0,by intro i; rw [hv]; exact Red.zero⟩
  obtain ⟨k,hk,y,hy,hr⟩ := Red.normalize v hv
  have nz : ∃ i j, linearForm P.ann (fun k => P.row (b k)) y i j ≠ 0 := by
    by_contra! hn
    have hn' (d : Slot → ℂ) (hd : dot (lifts d) v = 0) : dot d y = 0 := by
      have hu := Red.dot (Red.lifts d) (x := lifts d)
        (y := fun a => v a / v k) (b := y) hr
      rw [dot_div,hd,zero_div] at hu
      exact hu.unique Red.zero
    exact one_ne_zero (hy.symm.trans (P.kernel y (fun a => hn' _ (hb a)) (hn' _ hc) hn k))
  obtain ⟨i,j,hij⟩ := nz
  have hy' := redForm hw hl (v := fun a => v a / v k) hr i j
  rw [form_div] at hy'
  have hs := (he i j).div hy' hij
  have hq := hy'.ne hij
  rw [div_ne_zero_iff] at hq
  rw [div_div_eq_mul_div,mul_div_cancel_left₀ _ hq.1] at hs
  refine ⟨fun a => y a * (e i j / linearForm P.ann (fun k => P.row (b k)) y i j), fun a => ?_⟩
  have ht := (hr a).mul hs
  rwa [div_mul_cancel₀ _ hk] at ht

end DisjointCube
