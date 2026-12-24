import Ed9Height

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace OAI.NumberTheory.Beal.Cyclic.Nine.Simple

open Real Shape

def tri (p : Nat.Primes) : ℝ := hex.wild p.val

lemma tri01 (p : Nat.Primes) : tri p = 0 ∨ tri p = 1 := by
  simp only [tri,wild,n]
  by_cases hh : p.val = 3 <;> simp [hh]

lemma places (p : Nat.Primes) : 0 ≤ ram p ∧ 0 ≤ tri p ∧ ram p + tri p ≤ 1 := by
  rw [tri, wild, n, ram]
  split_ifs <;> norm_num
  omega

def Fee (q cut rate : ℝ) : Prop :=
  0 ≤ cut ∧ cut ≤ 1 ∧
  2*rate ≤ score q (hex.weightLog true) 1 cut +
           score q (hex.weightLog false) 1 cut

lemma rate5 : Fee (35/8) (3/5) 0.3716 := by
  unfold Fee; simp only [weightLog,score]
  exact ⟨by norm_num,by norm_num,by beal_num⟩

lemma rate6 : Fee 4 (2/3) 0.4003 := by
  unfold Fee; simp only [weightLog,score]
  exact ⟨by norm_num,by norm_num,by beal_num⟩

variable {p : Nat.Primes} {t z : PadicAlgCl p.val} {v D g h cut rate q m c : ℝ}

def Both (p : Nat.Primes) (q : ℝ) (t : PadicAlgCl p.val) (g : ℝ) : Prop :=
  ∀ z : PadicAlgCl p.val, z^2 = t →
    ∃ a b, hex.Local p q z a ∧ hex.Local p q (-z) b ∧ 2*g ≤ a+b

lemma Both.mono {g' : ℝ} (a : Both p q t g) (hgg : g' ≤ g) : Both p q t g' := by
  intro s hs
  obtain ⟨l,r,x,y,b⟩ := a s hs
  exact ⟨l,r,x,y,by linarith⟩

lemma quiet (ht : JExact t v (v-D)) (hd : 0 ≤ D)
    (hg : g ≤ -tri p/2) (hp : g ≤ -tri p/2-D-ram p + |v|/6) : Both p q t g := by
  intro s hs
  have f {r : PadicAlgCl p.val} (h : JExact r (v/2) (v/2 - (D+ram p))) :
      hex.Local p q r g := by
    refine .inactive h (by linarith [ram_bounds p]) ?_
    change g ≤ min (-(tri p/2)) (tri p/2 - tri p - (D + ram p) + |v/2|/(3:ℕ))
    rw [abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num),Nat.cast_ofNat]
    exact le_min (by linarith) (by linarith)
  have h := root hs ht
  exact ⟨g,g,f h,f h.neg,by linarith⟩

end OAI.NumberTheory.Beal.Cyclic.Nine.Simple
