import Adjust

/-!
# The pencil obstruction

Normalize the two remaining arrays independently. For weights converging
to a specified dual Fourier test and annihilating the selected moving
old entries, division by the product of
the two scales gives finite limits on *all* pivots. The graph lemma
therefore controls the mixed entries. The two limits must both consist
of constant rows, forcing a rank-one point in the pencil.
-/
noncomputable section
namespace RankOneAddition

abbrev ArrayR := R → Slot → ℂ
variable {L D : Factors} {P : Puncture} {e t : K} {X Y : ArrayR}

structure Residual (P : Puncture) (L : Factors) (e : K) (X : ArrayR) : Prop where
  ne : e ≠ 0
  small : Red e 0
  nonzero : ∃ i j, X i j ≠ 0
  limit : ∀ i j, Red (L j (right i) / e) (X i j)
  removed : ∀ i k, dot (P.tb k) (X i) = 0

theorem residual_exists (h : Rep T (prod L D)) (hc : Clean P L) :
    ∃ e X, Residual P L e X := by
  let V := fun p : R × Slot => L p.2 (right p.1)
  have hn : ∃ p, V p ≠ 0 := by
    by_contra! he
    obtain ⟨x,hx⟩ := h (.inr 0)
    have hr := hx (pivot (.inr 0))
    rw [piv (.inr 0) (.inr 0),ite_eq_left rfl] at hr
    have hv : act (prod L D) x (pivot (.inr 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      change x j * (V (0,j) * D j (right 1)) = 0
      rw [he,zero_mul,mul_zero]
    rw [hv] at hr
    exact one_ne_zero (hr.unique Red.zero)
  obtain ⟨⟨i,j⟩,hv,f,hf,hl⟩ := Red.normalize V hn
  let a := V (i,j)
  let U' := fun k l => f (k,l)
  refine ⟨a,U',hv,hc.1.2 i j,⟨i,j,?_⟩, fun k l => hl (k,l),?_⟩
  · exact fun hz => one_ne_zero (hf.symm.trans hz)
  · intro k l
    have ht := Red.dot (Red.lifts (P.tb l))
      (x := lifts (P.tb l)) (y := fun q => L q (right k) / a)
      (b := U' k) (fun q => hl (k,q))
    rw [dot_div, hc.2, zero_div] at ht
    exact ht.unique Red.zero

def Weight (P : Puncture) (L D : Factors) (a : G) (w : Slot → K) : Prop :=
  (∀ j, Red (w j) (P.test a 0 j)) ∧ ∀ i, act (prod L D) w (pivot (.inl i)) = 0

theorem make_weight (hl : Aligned P L) (hd : Aligned P D)
    (a : G) (ha : a = 7 ∨ a = 10) : ∃ w, Weight P L D a w := by
  let A := fun i j => prod L D j (pivot (.inl i))
  have hA (i j) : Red (A i j) (P.row (freq i) j) := by
    rw [← freq_pair,P.row_add]
    exact (hl.1 _ j).mul (hd.1 _ j)
  exact lifted_annihilator (A := A) hA P.dual_h (P.test a 0) (P.kills a ha)

def cross (P : Puncture) (a : G) (X Y : ArrayR) (i j : R) :=
  dot (P.test a 0) (X i * Y j)

theorem cross_limit {a : G} {w : Slot → K} (hx : Residual P L e X) (hy : Residual P D t Y)
    (hw : Weight P L D a w) (i j : R) :
    Red (act (prod L D) (fun k => w k / (e*t)) (right i,right j)) (cross P a X Y i j) := by
  have he : act (prod L D) (fun k => w k / (e*t)) (right i,right j) =
      ∑ k, w k * (L k (right i) / e * (D k (right j) / t)) := by
    apply Finset.sum_congr rfl
    intro k _
    simp only [prod,div_mul_div_comm]
    rw [div_mul_eq_mul_div,mul_div_assoc]
  rw [he]
  exact Red.total fun k => (hw.1 k).mul ((hx.limit i k).mul (hy.limit j k))

theorem graph_limit {a : G} {w : Slot → K} (h : Rep T (prod L D))
    (hx : Residual P L e X) (hy : Residual P D t Y) (hw : Weight P L D a w) :
    ∃ d, ∀ p, Red (act (prod L D) (fun k => w k / (e*t)) p) (act T d p) := by
  let d : Slot → ℂ := Sum.elim (fun _ => 0)
    (fun k => cross P a X Y 0 (if k = 0 then 1 else 2))
  refine ⟨d,h.graph piv rfl _ d ?_⟩
  rintro (i|k)
  · rw [act_div,hw.2,zero_div]
    exact Red.zero
  · exact cross_limit hx hy hw 0 _

theorem residual_constant (h : Rep T (prod L D)) (hl : Aligned P L) (hd : Aligned P D)
    (hx : Residual P L e X) (hy : Residual P D t Y) (i : R) :
    ∃ c, ∀ j, Y i j = c := by
  apply P.constant_row _ (hy.removed i)
  intro a ha l
  obtain ⟨w,hw⟩ := make_weight hl hd a ha
  obtain ⟨d,hg⟩ := graph_limit h hx hy hw
  have hmix := (hg (left l,right i)).mul hx.small
  rw [mul_zero] at hmix
  have he : act (prod L D) (fun k => w k / (e*t)) (left l,right i) * e =
      ∑ k, w k * (L k (left l) * (D k (right i) / t)) := by
    rw [act,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    simp only [prod]
    field_simp [hx.ne,hy.ne]
  rw [he] at hmix
  have hr : Red (∑ k, w k * (L k (left l) * (D k (right i) / t)))
      (dot (P.test a 0) (P.row (b l) * Y i)) :=
    Red.total fun k => (hw.1 k).mul ((hl.1 l k).mul (hy.limit i k))
  exact hr.unique hmix

theorem contradiction (h : Rep T (prod L D)) (hl : Clean P L) (hd : Clean P D) : False := by
  obtain ⟨e,X,hx⟩ := residual_exists h hl
  obtain ⟨t,Y,hy⟩ := residual_exists h.swap hd
  choose x hh using residual_constant h.swap hd.1 hl.1 hy hx
  choose y hk using residual_constant h hl.1 hd.1 hx hy
  obtain ⟨w,hw⟩ := make_weight hl.1 hd.1 7 (.inl rfl)
  obtain ⟨d,hg⟩ := graph_limit h hx hy hw
  have he (i j) : (-x i) * y j = pencil (fun k => d (.inr k)) i j := by
    have hc := (cross_limit hx hy hw i j).unique (hg (right i,right j))
    rw [penval] at hc
    rw [← hc]
    have hdot : ∑ k, P.test 7 0 k = -1 := by
      simpa only [dot,mul_one] using P.count 7 (.inl rfl)
    simp only [cross,dot,Pi.mul_apply,hh,hk,← Finset.sum_mul,hdot]
    ring
  obtain ⟨i,l,hi⟩ := hx.nonzero
  obtain ⟨j,m,hj⟩ := hy.nonzero
  rw [hh] at hi
  rw [hk] at hj
  exact mul_ne_zero (neg_ne_zero.mpr hi) hj
    (pencil_no_product (fun k => d (.inr k)) (fun i => -x i) y he i j)

theorem no_short : ¬BorderLE T 27 := by
  intro h
  obtain ⟨L,D,hq⟩ := reps (h.change num_slot.ge)
  obtain ⟨_,A,E,hr,hl,hd⟩ := arrange hq
  exact contradiction hr hl hd

end RankOneAddition
