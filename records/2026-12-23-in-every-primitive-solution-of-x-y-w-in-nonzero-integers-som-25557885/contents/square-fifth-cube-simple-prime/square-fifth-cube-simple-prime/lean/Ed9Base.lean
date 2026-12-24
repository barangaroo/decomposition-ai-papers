import OAI.NumberTheory.Beal.Cyclic.LocalRoot
import OAI.NumberTheory.Beal.Cyclic.FiberGlobal
import OAI.NumberTheory.Beal.Numerics
import OAI.NumberTheory.Beal.Jets.Peel

/-!
The first cyclic root has degree four. For each of the two square roots of its
input, the spectral comparison sees a square frame with one more square root.
We group the two possible signs in Both. The only wild prime is 2.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace OAI.NumberTheory.Beal.Cyclic.Nine

open Real Shape

def freq : ℝ := 12/5
def ram (p : Nat.Primes) : ℝ := if p.val = 2 then 1 else 0

def Fee (cut rate : ℝ) : Prop :=
  0 ≤ cut ∧ cut ≤ 1 ∧
  2*rate ≤ score freq (square.weightLog true) 1 cut +
           score freq (square.weightLog false) 1 cut

lemma five_rate : Fee (4/5) 0.567 := by
  unfold Fee; simp only [freq,weightLog,score]
  exact ⟨by norm_num,by norm_num,by beal_num⟩

lemma nine_rate : Fee (8/9) 0.595 := by
  unfold Fee; simp only [freq,weightLog,score]
  exact ⟨by norm_num,by norm_num,by beal_num⟩

lemma five_budget :
    log 4 + square.delta + max 0 (log 8 + budget freq) + 4*log 2 <
      (0.567/2 - 1/4) * (360 * log 2) := by
  simp only [delta,e,budget,freq]
  beal_num

lemma nine_budget :
    log 5 + square.delta + max 0 (log 16 + budget freq) + (9/4)*log 2 <
      (0.595/4 - 1/8) * (360 * log 2) := by
  simp only [delta,e,budget,freq]
  beal_num

variable {p : Nat.Primes} {t z : PadicAlgCl p.val} {v D g h cut rate : ℝ}

lemma ram01 (p : Nat.Primes) : ram p = 0 ∨ ram p = 1 := by
  unfold ram
  split <;> simp

lemma ram_bounds (p : Nat.Primes) : 0 ≤ ram p ∧ ram p ≤ 1 := by
  rcases ram01 p with f|f <;> rw [f] <;> norm_num

lemma two (p : Nat.Primes) : VExact p.val (2 : PadicAlgCl p.val) (ram p) :=
  VExact.two

lemma jtwo (p : Nat.Primes) :
    JExact (2 : PadicAlgCl p.val) (ram p) (ram p-1) := by
  exact JExact.two_of (two p)

def Both (p : Nat.Primes) (t : PadicAlgCl p.val) (g : ℝ) : Prop :=
  ∀ z : PadicAlgCl p.val, z^2 = t →
    ∃ a b, square.Local p freq z a ∧ square.Local p freq (-z) b ∧ 2*g ≤ a+b

lemma Both.mono {g' : ℝ} (a : Both p t g) (hgg : g' ≤ g) : Both p t g' := by
  intro s hs
  obtain ⟨l,r,x,y,b⟩ := a s hs
  exact ⟨l,r,x,y,by linarith⟩

lemma root (hz : z^2 = t) (ht : JExact t v (v-D)) :
    JExact z (v/2) (v/2 - (D+ram p)) := by
  subst t
  have h2 : VExact p.val ((2:ℕ) : PadicAlgCl p.val) (ram p) := by simpa using two p
  have h := ht.of_pow h2
  rw [Nat.cast_ofNat] at h
  exact h.mono (by linarith)

/-- For a zero-weight pair it suffices to pay the jet loss above |v|/4. -/
lemma quiet (ht : JExact t v (v-D)) (hd : 0 ≤ D)
    (hg : g ≤ -ram p) (hp : g ≤ -D - ram p + |v|/4) : Both p t g := by
  intro s hs
  have f {r : PadicAlgCl p.val} (h : JExact r (v/2) (v/2 - (D+ram p))) :
      square.Local p freq r g := by
    refine .inactive h (by linarith [ram_bounds p]) ?_
    change g ≤ min (-ram p) (ram p - ram p - (D + ram p) + |v/2|/(2:ℕ))
    rw [abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num),Nat.cast_ofNat]
    exact le_min hg (by linarith)
  have h := root hs ht
  exact ⟨g,g,f h,f h.neg,by linarith⟩

lemma active_one (b : Bool) (a : Fee cut rate)
    (hz : JBound (z - ε b) (h-ram p) (h-ram p-1))
    (hm : 4*ram p ≤ h) (hp : 0 < h) (hl : (h-4*ram p)*cut ≤ h-3*ram p-1) :
    square.Local p freq z (2*square.vf p.val b+(h-4*ram p)*score freq (square.weightLog b) 1 cut) := by
  have hv : square.vf p.val b ≤ ram p := square.vf_le p.val b
  have hw := (ram_bounds p).1
  refine Local.scaled b (h-4*ram p) cut (score freq (square.weightLog b) 1 cut) hz ?_ (by linarith) a.1 a.2.1 ?_ ?_ le_rfl ?_
  · change ram p < h - ram p - ram p
    linarith
  · change h - 4*ram p ≤ h - ram p - ram p + ram p - 2*square.vf p.val b
    linarith
  · change _ ≤ h - ram p - ram p + ram p - 2*square.vf p.val b - 1
    linarith
  · exact le_rfl

lemma active (a : Fee cut rate) (ht : JExact (t-1) h (h-1))
    (hm : 4*ram p ≤ h) (hp : 0 < h) (hl : (h-4*ram p)*cut ≤ h-3*ram p-1) :
    Both p t ((h-4*ram p)*rate+3/2*ram p) := by
  intro s hs
  rw [←hs] at ht
  have vf1 : square.vf p.val true = ram p := rfl
  have vf2 : square.vf p.val false = ram p/2 := rfl
  have hscores := mul_le_mul_of_nonneg_left a.2.2 (sub_nonneg.mpr hm)
  rcases ht.peel_sq_one (two p) (by linarith) (by linarith) with ⟨e,_⟩|⟨e,_⟩
  · refine ⟨_,_,active_one true a e.bound hm hp hl,active_one false a ?_ hm hp hl,by linarith⟩
    simpa [ε,sub_eq_add_neg,add_comm] using e.bound.neg
  · refine ⟨_,_,active_one false a ?_ hm hp hl,active_one true a ?_ hm hp hl,by linarith⟩
    · simpa [ε] using e.bound
    · simpa [ε,sub_eq_add_neg,add_comm] using e.bound.neg

end OAI.NumberTheory.Beal.Cyclic.Nine
