import Ed9Second

/-! Apply the local lemmas to each finite embedding of the two orbits. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace OAI.NumberTheory.Beal.Cyclic.Nine

open Real Shape

variable {x b c : ℤ} {p : Nat.Primes} {K T : Type*} [Field K] [Field T]

lemma map_x5 (σ : K →+* T) (r x : K) (i : Bool) :
    σ (X5 r x i) = X5 (σ r) (σ x) i := by simp [X5,side_map]

lemma map_y5 (σ : K →+* T) (r : K) (i : Bool) :
    σ (Y5 r i) = Y5 (σ r) i := by simp [Y5]

lemma map_x9 (σ : K →+* T) (a : K) (W : Bool → K) (i : Bool × Bool) :
    σ (X9 a W i) = X9 (σ a) (fun j => σ (W j)) i := by simp [X9,Vcoord,side_map]

lemma map_y9 (σ : K →+* T) (a : K) (W : Bool → K) (i : Bool × Bool) :
    σ (Y9 a W i) = Y9 (σ a) (fun j => σ (W j)) i := by simp [Y9,Vcoord,side_map]

lemma Numbers.five_fin (N : Numbers x b c) (fb : Full 5 b.natAbs) (fc : Full 9 c.natAbs)
    {r : Qbar} (hr : r^2=c) (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val) :
    ∃ u : Bool → ℝ, (∀ i, Clean p (σ (X5 r x i)) (σ (Y5 r i)) ∧
      Both p (σ (X5 r x i) / σ (Y5 r i)) (u i)) ∧
      Fintype.card Bool * (0.567/2 * ord b p - 4*ram p) ≤ ∑ i, u i := by
  have d := N.local_data p (r:=σ r) (by rw [←map_pow,hr,map_intCast])
  obtain ⟨a,f,h,k,e⟩ := d.packet5 (by simpa using full_at fb p) (by simpa using full_at fc p)
  refine ⟨fun i => bif i then a else f,?_,?_⟩
  · intro i
    rw [map_x5,map_y5,map_intCast]
    cases i
    · exact ⟨d.neg.clean5,k⟩
    · exact ⟨d.clean5,h⟩
  · rw [Fintype.sum_bool,Fintype.card_bool,Nat.cast_ofNat]
    change _ ≤ a+f
    linarith

lemma Numbers.nine_fin (N : Numbers x b c) (fb : Full 9 b.natAbs) (fc : Full 5 c.natAbs)
    {r a : Qbar} (hr : r^2=c) (ha : a^2=r) {W : Bool → Qbar} (hw : Lifts (x:Qbar) r W)
    (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val) :
    ∃ u : Bool × Bool → ℝ, (∀ i, Clean p (σ (X9 a W i)) (σ (Y9 a W i)) ∧
      Both p (σ (X9 a W i) / σ (Y9 a W i)) (u i)) ∧
      Fintype.card (Bool × Bool) * (0.595/4 * ord b p - (9/4)*ram p) ≤ ∑ i, u i := by
  have d := N.local_data p (r:=σ r) (by rw [←map_pow,hr,map_intCast])
  have e : (σ a)^2 = σ r := by rw [←map_pow,ha]
  have na : σ a ≠ 0 := fun h => d.nr (by rw [←e,h]; norm_num)
  have w := hw.map σ
  rw [map_intCast] at w
  obtain ⟨l,f,hl,hf,q⟩ := d.packet9 (by simpa using full_at fb p) (by simpa using full_at fc p)
  obtain ⟨u,v,hu,hv,el⟩ := hl _ (w true)
  obtain ⟨s,t,hs,ht,ef⟩ := hf _ (w false)
  refine ⟨fun i => bif i.1 then (bif i.2 then u else v) else (bif i.2 then s else t),?_,?_⟩
  · rintro ⟨i,j⟩
    rw [map_x9,map_y9,xy9 na]
    constructor
    · have g := w.vsq d.nr e i j
      cases i
      · exact d.neg.clean9 e g
      · exact d.clean9 e g
    · cases i <;> cases j
      · exact ht
      · exact hs
      · exact hv
      · exact hu
  · rw [Fintype.sum_prod_type,Fintype.sum_bool,Fintype.sum_bool,Fintype.sum_bool,
      Fintype.card_prod,Fintype.card_bool]
    push_cast
    change _ ≤ (u+v)+(s+t)
    linarith only [q,el,ef]

end OAI.NumberTheory.Beal.Cyclic.Nine
