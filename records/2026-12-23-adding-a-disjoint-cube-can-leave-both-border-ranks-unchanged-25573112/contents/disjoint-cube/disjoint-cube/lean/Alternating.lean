import Plane

/-!
# Projecting both indices off the all-ones vector

A nonzero alternating image makes the points on its support, together
with the omitted point, lie in a fixed three-dimensional space. The two
preceding lemmas exclude this.
-/

noncomputable section
namespace DisjointCube

def da (A : Rect) (i : B) (g : G) := out A i g - out A 0 g
def dp (i : B) (g : G) := pt i g - pt 0 g
def wedge (A : Rect) (i j : B) (g : G) := da A i g * dp j g - da A j g * dp i g

def alt (u : Rect) (i j : B) :=
  (u i j - u 0 j - u i 0) - (u j i - u 0 i - u j 0)

variable {A : Rect} {p : H} {r : H → ℂ}

theorem Defect.alternating (hd : Defect A p r) (i j : B) (g : G) :
    wedge A i j g = coef r g * alt (err A p) i j := by
  obtain ⟨v,hv⟩ := hd.at_point g
  unfold wedge da dp alt
  have h0 : b 0 + b j = b j + b 0 := add_comm _ _
  have h1 : b 0 + b i = b i + b 0 := add_comm _ _
  have h2 : b j + b i = b i + b j := add_comm _ _
  have hx := hv 0 j
  have hy := hv 0 i
  have hz := hv j i
  rw [h0] at hx
  rw [h1] at hy
  rw [h2] at hz
  linear_combination hv i j - hx - hv i 0 - hz + hy + hv j 0

theorem Defect.zero_wedge (hd : Defect A p r) (i j : B) (g : G) :
    da A i g * dp j g = da A j g * dp i g := by
  by_contra hne
  let E := alt (err A p)
  have he : coef r g * E i j ≠ 0 := (hd.alternating i j g) ▸ sub_ne_zero.mpr hne
  obtain ⟨hg,hn⟩ := mul_ne_zero_iff.mp he
  have hz : coef r 0 = 0 := by
    apply (mul_eq_zero.mp _).resolve_right hn
    rw [show E = _ from rfl,← hd.alternating]
    simp [wedge,dp,pt]
  let S := insert (0 : G) (active r)
  have hs : 5 ≤ S.card := by
    have ha : 0 ∉ active r := by simp [hz]
    rw [show S = _ from rfl,Finset.card_insert_of_notMem ha]
    exact Nat.succ_le_succ (four r g hg)
  have rel (k : G) (hk : k ∈ S) (a) :
      E i j * dp a k = E i a * dp j k - E j a * dp i k := by
    rcases Finset.mem_insert.mp hk with rfl|hk'
    · simp [dp,pt]
    have hn' := (active_iff r k).mp hk'
    apply mul_left_cancel₀ hn'
    rw [mul_sub, ← mul_assoc, ← mul_assoc, ← mul_assoc]
    unfold E
    rw [← hd.alternating,← hd.alternating,← hd.alternating]
    unfold wedge
    ring
  let m : Fin 3 → G → ℂ := ![pt 0,dp i,dp j]
  let c : B → Fin 3 → ℂ := fun a => ![1,-E j a / E i j,E i a / E i j]
  apply no_plane hs m c
  intro k hk a
  have hh := rel k hk a
  simp [act,m,c,Fin.sum_univ_succ]
  apply mul_left_cancel₀ hn
  calc
    _ = E i j * (dp a k + pt 0 k) := by rw [dp,sub_add_cancel]
    _ = _ := by rw [mul_add,hh]; field_simp [hn]; ring

end DisjointCube
