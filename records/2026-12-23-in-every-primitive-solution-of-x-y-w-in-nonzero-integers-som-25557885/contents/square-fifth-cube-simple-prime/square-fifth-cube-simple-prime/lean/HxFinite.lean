import HxFamily

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace OAI.NumberTheory.Beal.Cyclic.Nine.Simple

open Real Shape

variable {x b c : ℤ} {K T : Type*} [Field K] [Field T]

def gain (b : ℤ) (j : ℝ) (p : Nat.Primes) : ℝ :=
  j * ord b p - 4/3*ram p - 0.501*tri p

lemma paid (b : ℤ) (j : ℝ) :
    HasPrimeSum (gain b j) (j * H b - 4/3*log 2 - 0.501*log 3) :=
  (gains b j (4/3)).sub (HasPrimeSum.three.const_mul 0.501)

lemma five_fin (N : Equation x b c) (fb : Full 6 b.natAbs) (fc : Full 5 c.natAbs)
    {r : Qbar} (hr : r^2=c) (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val) :
    ∃ u : Unit → ℝ, (∀ i, Bounded p 0 (σ (X r x i)) (σ (Y r x i)) ∧
      Both p (35/8) (σ (X r x i) / σ (Y r x i)) (u i)) ∧
      Fintype.card Unit * (gain c (0.3716/2) p - 0*ram p/3) ≤ ∑ i, u i := by
  have d := N.local_data p (r:=σ r) (by rw [←map_pow,hr,map_intCast])
  have h := packet5 d (by simpa using full_at fc p) (by simpa using full_at fb p)
  have e := clean5 d
  refine ⟨fun _ => cost5 p (ord c p),?_,?_⟩
  · intro i
    rw [X,Y,map_add,map_sub,map_intCast]
    refine ⟨⟨e,?_,?_⟩,h⟩
    · rw [zero_mul]; exact e.left
    · rw [zero_mul]; exact e.right
  · simp [gain,cost5]

lemma map_u (σ : K →+* T) (a : K) (W : Bool → K) (i : Bool) :
    σ (U a W i) = U (σ a) (fun j => σ (W j)) i := by simp [U,Vcoord]

lemma map_v (σ : K →+* T) (a : K) (W : Bool → K) (i : Bool) :
    σ (V a W i) = V (σ a) (fun j => σ (W j)) i := by simp [V,Vcoord]

lemma six_fin (N : Numbers x b c) (fb : Full 6 b.natAbs) (fc : Full 5 c.natAbs)
    {r a : Qbar} (hr : r^2=c) (ha : a^2=r) {W : Bool → Qbar} (hw : Lifts (x:Qbar) r W)
    (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val) :
    ∃ u : Bool → ℝ, (∀ i, Bounded p (1/2) (σ (U a W i)) (σ (V a W i)) ∧
      Both p 4 (σ (U a W i) / σ (V a W i)) (u i)) ∧
      Fintype.card Bool * (gain b (0.4003/4) p - (1/2)*ram p/3) ≤ ∑ i, u i := by
  have d := N.local_data p (r:=σ r) (by rw [←map_pow,hr,map_intCast])
  have e : (σ a)^2 = σ r := by rw [←map_pow,ha]
  have na : σ a ≠ 0 := fun h => d.nr (by rw [←e,h]; norm_num)
  have w := hw.map σ
  rw [map_intCast] at w
  obtain ⟨l,f,hl,hf,q⟩ := packet6 d (by simpa using full_at fb p) (by simpa using full_at fc p)
    (w true) (w false)
  refine ⟨fun i => bif i then l else f,?_,?_⟩
  · intro i
    rw [map_u,map_v,uv na]
    constructor
    · constructor
      all_goals
        have g := w.vsq d.nr e i true
        cases i
        · have h := clean6 d.neg e g
          try rw [show (1:ℝ)/2 * ram p = ram p/2 by ring]
          first | exact h.1 | exact h.2.1 | exact h.2.2
        · have h := clean6 d e g
          try rw [show (1:ℝ)/2 * ram p = ram p/2 by ring]
          first | exact h.1 | exact h.2.1 | exact h.2.2
    · cases i
      · exact hf
      · exact hl
  · rw [Fintype.sum_bool,Fintype.card_bool,Nat.cast_ofNat]
    change _ ≤ l+f
    unfold cost6 at q
    unfold gain
    linarith only [q]

end OAI.NumberTheory.Beal.Cyclic.Nine.Simple
