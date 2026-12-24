import HxFirst
import HxRise

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace OAI.NumberTheory.Beal.Cyclic.Nine.Simple

open Real Shape

variable {p : Nat.Primes} {x b c r w u : PadicAlgCl p.val} {m v : ℝ}

def cost6 (p : Nat.Primes) (m : ℝ) := 0.4003/4*m - 3/2*ram p - 0.501*tri p

lemma pair6 (hm : 6 ≤ m) (s : w^2+u^2=1)
    (hw : JExact (w^2) (m-2*ram p) (m-2*ram p-1)) :
    ∃ i j, Both p 4 (cay w) i ∧ Both p 4 (cay u) j ∧ 2*cost6 p m ≤ i+j := by
  have d := hw.neg
  rw [show -(w^2)=u^2-1 by linear_combination -s] at d
  refine ⟨_,_,rise6 hm hw,drop6 hm d,?_⟩
  unfold cost6
  linarith [places p]

lemma packet6 (F : Data p x b c r m v) (hm : m=0 ∨ 6 ≤ m) (hv : v=0 ∨ 5 ≤ v)
    (hw : w^2=mid r x) (hu : u^2=mid r (-x)) :
    ∃ i j, Both p 4 (cay w) i ∧ Both p 4 (cay u) j ∧ 2*cost6 p m ≤ i+j := by
  have s : w^2+u^2=1 := by rw [hw,hu,mid_sum _ _ F.nr]
  rcases hm with e|e
  · have each : ∀ y z : PadicAlgCl p.val, Data p y b c r m v → z^2=mid r y →
        Both p 4 (cay z) (-(3/2)*ram p - 0.501*tri p) := by
      intro y z G hz
      have t := mid_sum r y G.nr
      rw [←hz] at t
      rcases hv with g|g
      · exact far6 (by rw [hz]; exact G.flat e g) (G.neg.flat e g) t (by norm_num) (by linarith)
      · exact far6 (by rw [hz]; exact G.pole (by linarith)) (G.neg.pole (by linarith)) t
          (by norm_num) (by linarith)
    refine ⟨_,_,each _ _ F hw,each _ _ F.neg hu,?_⟩
    unfold cost6
    linarith
  · rcases F.near (by linarith) with h|h
    · exact pair6 e s (by rwa [hw])
    · obtain ⟨_,_,a,d,q⟩ := pair6 e ((add_comm _ _).trans s) (by rwa [hu])
      exact ⟨_,_,d,a,by linarith⟩

/-- A unimodular change of the two coordinates preserves their finite content. -/
lemma clean5 (F : Data p x b c r m v) : Clean p (x+r) (x-r) := by
  have j := F.clean5
  rw [add_comm x]
  have d : r+x-2*r=x-r := by ring
  refine ⟨j.left,d ▸ j.left.sub j.right,?_⟩
  intro l h k
  have g := h.sub k
  rw [show r+x-(x-r)=2*r by ring] at g
  exact j.cap l h g

lemma clean6 {a V : PadicAlgCl p.val} (F : Data p x b c r m v)
    (ha : a^2=r) (hV : V^2=2*(r+x)) :
    Clean p (2*a+V) (2*a-V) ∧
    VBound p.val (2*a+V) (ram p/2) ∧ VBound p.val (2*a-V) (ram p/2) := by
  have j := F.clean9 ha hV
  have e := places p
  have d : 2*a+V-2*V=2*a-V := by ring
  refine ⟨⟨j.right,d ▸ j.right.sub j.left,?_⟩,?_⟩
  · intro l h k
    have g := h.sub k
    rw [show 2*a+V-(2*a-V)=2*V by ring] at g
    exact j.cap l g h
  · have av : VBound p.val a 0 := sqrt_integral (ha.symm ▸ F.rv.bound.mono (by linarith [F.vr]))
    have l := ((two p).bound.mul av).mono (show ram p/2 ≤ ram p+0 by linarith)
    have H : VBound p.val V (ram p/2) := by
      by_cases h : V=0
      · rw [h]; exact VBound.zero
      have val := vExact_padVal h
      have k := val.pow 2
      rw [hV,Nat.cast_ofNat] at k
      exact val.bound.mono (by linarith [k.bound_iff.mp ((two p).bound.mul F.rx0)])
    exact ⟨l.add H,l.sub H⟩

end OAI.NumberTheory.Beal.Cyclic.Nine.Simple
