import Border

/-!
# Moving annihilators and small corrections

Use the algebraic pairing without conjugation. Given dual test rows at
the limit, solve for infinitesimal corrections to satisfy every moving
constraint exactly, without altering the limit.
-/
noncomputable section
namespace RankOneAddition
variable {I J F : Type} [Fintype I] [Fintype J] [Field F]

def dot (x y : J → F) : F := ∑ j, x j * y j

theorem dot_comm (x y : J → F) : dot x y = dot y x :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem dot_sub (a x y : J → F) : dot a (x-y) = dot a x - dot a y := by
  simp only [dot,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem dot_div (a x : J → F) (s : F) : dot a (fun j => x j / s) = dot a x / s := by
  simp only [dot,div_eq_mul_inv,← mul_assoc,Finset.sum_mul]

theorem dot_act (a : J → F) (V : I → J → F) (x : I → F) :
    dot a (act V x) = ∑ i, x i * dot a (V i) := by
  simp only [dot,act,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

def lifts (d : I → ℂ) : I → K := fun i => lift (d i)

omit [Fintype I] in
theorem Red.lifts (d : I → ℂ) (i : I) : Red (RankOneAddition.lifts d i) (d i) := Red.const _

theorem Red.dot {x y : J → K} {a b : J → ℂ}
    (hx : ∀ j, Red (x j) (a j)) (hy : ∀ j, Red (y j) (b j)) :
    Red (dot x y) (dot a b) := Red.total fun j => (hx j).mul (hy j)

variable [DecidableEq I] {A D : I → J → K} {a d : I → J → ℂ}

/-- Subtract an infinitesimal combination of A to annihilate D.
The two matrices can both move and need only be dual after specialization. -/
theorem correct (hA : ∀ i j, Red (A i j) (a i j))
    (hD : ∀ i j, Red (D i j) (d i j))
    (hd : ∀ i k, dot (d k) (a i) = if i = k then 1 else 0)
    {x : J → K} {y : J → ℂ} (hx : ∀ j, Red (x j) (y j)) (hy : ∀ i, dot (d i) y = 0) :
    ∃ c : I → K, (∀ i, Red (c i) 0) ∧ ∀ k, dot (D k) (x - act A c) = 0 := by
  let M := fun i k => dot (D k) (A i)
  let m := fun i k => dot (d k) (a i)
  have hM (i k) : Red (M i k) (m i k) := Red.dot (hD k) (hA i)
  have fm : Free m := pivFree hd
  obtain ⟨c,hc⟩ := (fm.move hM).solve rfl (fun k => dot (D k) x)
  refine ⟨c, fm.reduce_zero hM c ?_, ?_⟩
  · intro k
    rw [hc,← hy k]
    exact Red.dot (hD k) hx
  · intro k
    rw [dot_sub,dot_act,← hc]
    exact sub_self _

theorem lifted_annihilator (hA : ∀ i j, Red (A i j) (a i j))
    (hd : ∀ i k, dot (d i) (a k) = if i = k then 1 else 0)
    (y : J → ℂ) (hy : ∀ i, dot y (a i) = 0) :
    ∃ x : J → K, (∀ j, Red (x j) (y j)) ∧ ∀ i, dot x (A i) = 0 := by
  have hds (i k) : dot (a k) (d i) = if i = k then 1 else 0 := (dot_comm _ _).trans (hd i k)
  obtain ⟨c,hc,hz⟩ := correct (fun i => Red.lifts (d i)) hA hds (Red.lifts y)
    (fun i => (dot_comm _ _).trans (hy i))
  refine ⟨lifts y - act (fun i => lifts (d i)) c, ?_, fun i => (dot_comm _ _).trans (hz i)⟩
  intro j
  have hr := Red.act (fun i => Red.lifts (d i)) (y := fun _ => 0) hc j
  have he : act d (fun _ => 0) j = 0 := by simp [act]
  rw [he] at hr
  simpa only [Pi.sub_apply,sub_zero] using (Red.lifts y j).sub hr

end RankOneAddition
