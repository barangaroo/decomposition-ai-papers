import Mixed

/-!
# The rank-one error in the linear obstruction

Right rows measured modulo a common direction have finite limits after
division by the mixed pivot. On old character vectors the output equations
have the form (A p) ⊗ p = error + (m_{i+j} - m_j) with a fixed error
matrix multiplied by a scalar function whose frequencies lie in H.
-/
noncomputable section
namespace DisjointCube

variable {P : Puncture} {L D : Factors} {w : Tests} {s : K} {A : B → B → ℂ}
abbrev Rect := B → B → ℂ
def err (A : Rect) (h : H) (i j : B) := mix (A i) j h

theorem transfer_row (hl : Aligned P L) (hd : Clean P D)
    (hw : ∀ i, Weight P L D i (w i)) (hm : Mixed L D w s A)
    (p h : H) {c : K} {r : ℂ} (hr : Red c r)
    (hc : dot (lifts P.tc) (fun j => D j (right h)) =
      c * dot (lifts P.tc) (fun j => D j (right p))) :
    ∃ v : G → ℂ, ∀ i j, err A h i j =
      r * err A p i j + (v (b i + b j) - v (b j)) := by
  let z := fun k => (D k (right h) - c * D k (right p)) / s
  have cz (f : Slot → K) : dot f z = (dot f (fun j => D j (right h)) -
      c * dot f (fun j => D j (right p))) / s := by
    unfold z
    rw [dot_div]
    simp only [dot, mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
    congr 2
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hb (i) : dot (lifts (P.tb i)) z = 0 := by
    rw [cz,hd.2,hd.2,mul_zero,sub_self,zero_div]
  have he : dot (lifts P.tc) z = 0 := by rw [cz,hc,sub_self,zero_div]
  let d := fun i j => err A h i j - r * err A p i j
  have hz (i j) : Red (linearForm w (oldRows L) z i j) (d i j) := by
    have hh := (hm i j h).sub (hr.mul (hm i j p))
    have hu : linearForm w (oldRows L) z i j =
        act (prod L D) (w i) (left j,right h) / s -
          c * (act (prod L D) (w i) (left j,right p) / s) := by
      simp only [linearForm,dot,Pi.mul_apply,z,oldRows,act,prod,Finset.sum_div,
        Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [hu]
    exact hh
  obtain ⟨y,hy⟩ := finite_row hw hl _ _ hb he hz
  let v := fun a => (∑ k, P.row a k * y k) / 29
  refine ⟨v, fun i j => ?_⟩
  have hv := (hz i j).unique (redForm hw hl hy i j)
  apply (sub_eq_iff_eq_add').mp
  refine hv.trans ?_
  simp only [v,linearForm,dot,Pi.mul_apply,P.ann_eq,Finset.sum_div,
    ← Finset.sum_sub_distrib,P.row_add]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The same nonzero A occurs in every column. -/
def Defect (A : Rect) (p : H) (r : H → ℂ) :=
  ∀ h, ∃ v : G → ℂ, ∀ i j, err A h i j =
    r h * err A p i j + (v (b i + b j) - v (b j))

theorem obtain_defect (h : Rep T (prod L D)) :
    ∃ A p r, Defect A p r ∧ ∃ i j, A i j ≠ 0 := by
  obtain ⟨P,L',D',h',hl,hd⟩ := arrange h
  obtain ⟨w,t,a,hw,hm,ha⟩ := mixed_limit h' hl.1 hd.1
  obtain ⟨p,c,r,hr,hc⟩ := ratios (fun q => dot (lifts P.tc) (fun j => D' j (right q)))
  exact ⟨a,p,r,fun q => transfer_row hl.1 hd hw hm _ _ (hr q) (hc q),ha⟩

def pt (i : B) (g : G) := ch (b i) g
def out (A : Rect) (i : B) (g : G) := ∑ k, A i k * pt k g
def coef (r : H → ℂ) (g : G) := ∑ q, ch (freq q) g * r q

theorem mask_sum (i j : B) (g : G) :
    ∑ h, ch (freq h) g * mask i j h = pt i g * pt j g := by
  simp [mask_old,freq_sum,pt,ch_add]

theorem err_sum (A : Rect) (i j : B) (g : G) :
    ∑ h, ch (freq h) g * err A h i j = out A i g * pt j g := by
  simp only [err,mix,Finset.mul_sum,out, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_assoc, ← mask_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem Defect.at_point {p r} (hd : Defect A p r) (g : G) :
    ∃ v : G → ℂ, ∀ i j, out A i g * pt j g = coef r g * err A p i j +
      (v (b i + b j) - v (b j)) := by
  choose u hu using hd
  refine ⟨fun x => ∑ h, ch (freq h) g * u h x, fun i j => ?_⟩
  rw [← err_sum,coef,Finset.sum_mul,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro h _
  rw [hu]
  ring

end DisjointCube
