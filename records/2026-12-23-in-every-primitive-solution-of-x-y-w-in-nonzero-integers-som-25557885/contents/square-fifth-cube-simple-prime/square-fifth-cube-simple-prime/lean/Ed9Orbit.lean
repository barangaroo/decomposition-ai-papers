import Ed9Content

/-! Adapted from the envelope and summation argument of openai/math,
d8a83e95f2784780115951f4e26343f0de305676,
lean/OAI/NumberTheory/Beal/Cyclic/FiberGlobal.lean, Apache License 2.0.
We take square roots only and allow nonzero finite content.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace OAI.NumberTheory.Beal.Cyclic.Nine

open Real Shape

def side {R : Type*} [Neg R] (a : R) (b : Bool) := bif b then a else -a

@[simp] lemma side_true {R : Type*} [Neg R] (a : R) : side a true = a := rfl
@[simp] lemma side_false {R : Type*} [Neg R] (a : R) : side a false = -a := rfl

lemma side_pow {R : Type*} [Ring R] (z : R) (i : Bool) : (side z i)^2 = z^2 := by
  cases i <;> simp

lemma side_map {R T : Type*} [Ring R] [Ring T] (σ : R →+* T) (z : R) (i : Bool) :
    σ (side z i) = side (σ z) i := by cases i <;> simp

lemma side_all {R : Type*} [Field R] {z w : R} (h : z^2=w^2) :
    ∃ i : Bool, z=side w i := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with a|a
  · exact ⟨true,a⟩
  · exact ⟨false,a⟩

variable {ι : Type}

structure Orbit (X Y : ι → Qbar) : Prop where
  x : ∀ i, X i ≠ 0
  y : ∀ i, Y i ≠ 0
  xy : ∀ i, X i ≠ Y i
  stable : ∀ (σ : Qbar →+* Qbar) i, ∃ j, σ (X i / Y i) = X j / Y j

variable {X Y : ι → Qbar}

private def OK (r : Qbar) := r ≠ 0 ∧ r ≠ 1 ∧ r ≠ -1

private lemma OK.inv {r : Qbar} (h : OK r) : OK r⁻¹ := by
  simp [OK, inv_eq_iff_eq_inv] at *
  exact h

private lemma Orbit.avoids (fam : Orbit X Y) (i : ι)
    {r : Qbar} (h : r ^ 2 = X i / Y i) : OK r := by
  have eq := (div_eq_iff (fam.y i)).mp h.symm
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · exact fam.x i (by simpa using eq)
  · exact fam.xy i (by simpa using eq)
  · exact fam.xy i (by simpa using eq)

private lemma envelope [Fintype ι] (fam : Orbit X Y) (w : Qbar) :
    ∃ R : Finset Qbar,
      (∀ i r, r ^ 2 = X i / Y i → r ∈ R) ∧
      R.card ≤ 2 * (Fintype.card ι * 2) ∧
      (∀ r ∈ R, OK r) ∧ inverseStable w R := by
  classical
  let S := Finset.univ.biUnion fun i => Polynomial.nthRootsFinset 2 (X i / Y i)
  have card : S.card ≤ Fintype.card ι * 2 :=
    Finset.card_biUnion_le_card_mul _ _ _ fun _ _ =>
      (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  have mem (r : Qbar) : r ∈ S ↔ ∃ i, r ^ 2 = X i / Y i := by
    simp [S, Polynomial.mem_nthRootsFinset (show 0<2 by decide)]
  have ok (r : Qbar) (hr : r ∈ S) : OK r := by
    obtain ⟨i,eq⟩ := (mem r).mp hr
    exact fam.avoids i eq
  refine ⟨S ∪ S.image Inv.inv, ?_, ?_, ?_, ?_⟩
  · exact fun i r h => Finset.mem_union_left _ ((mem r).mpr ⟨i,h⟩)
  · rw [two_mul]
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add card (Finset.card_image_le.trans card))
  · intro r hr
    simp only [Finset.mem_union, Finset.mem_image] at hr
    rcases hr with h|⟨r,h,rfl⟩
    · exact ok r h
    · exact (ok r h).inv
  · intro r hr σ
    have map (z : Qbar) (hz : z ∈ S) : σ z ∈ S := by
      obtain ⟨i,eq⟩ := (mem z).mp hz
      rw [mem, ← map_pow, eq]
      exact fam.stable σ i
    simp only [Finset.mem_union, Finset.mem_image] at hr ⊢
    rcases hr with h|⟨r,h,rfl⟩
    · exact ⟨fun _ => .inl (map _ h), fun _ => .inr ⟨_, map _ h, rfl⟩⟩
    · rw [map_inv₀, inv_inv]
      exact ⟨fun _ => .inr ⟨_, map _ h, rfl⟩, fun _ => .inl (map _ h)⟩

def arch (x y : ℂ) := log (√‖x‖ + √‖y‖)

lemma pair_place {p : Nat.Primes} (σ : Qbar →+* PadicAlgCl p.val)
    {x y a b : Qbar} (hx : x ≠ 0) (hy : y ≠ 0)
    (ha : a^2=x) (hb : b^2=y)
    {g : ℝ} (c : Clean p (σ x) (σ y)) (h : Both p (σ x / σ y) g) :
    ∃ f : Bool → ℝ, (∀ i, square.Local p freq (σ (side a i) / σ b) (f i) ∧
      square.padMin (σ (side a i)) (σ b) ≤ ram p) ∧
      2*g ≤ ∑ i, (f i + square.padMin (σ (side a i)) (σ b)) := by
  have d i := c.pad (s:=σ (side a i)) (t:=σ b)
      (by rw [←map_pow, side_pow, ha]) (by rw [←map_pow, hb])
      (((map_ne_zero σ).mpr) hx) (((map_ne_zero σ).mpr) hy)
  obtain ⟨l,r,hl,hr,sum⟩ := h (σ a/σ b) (by rw [div_pow,←map_pow,←map_pow,ha,hb])
  refine ⟨fun i => bif i then l else r,fun i => ⟨?_,(d i).2⟩,?_⟩
  · cases i
    · simpa [neg_div] using hr
    · exact hl
  · rw [Fintype.sum_bool]
    change 2*g ≤ (l+_) + (r+_)
    linarith only [sum,(d true).1,(d false).1]

lemma orbit_bound [Fintype ι] [Nonempty ι] (global : Global Shape.Local)
    (fam : Orbit X Y) {A G : ℝ} {g : Nat.Primes → ℝ} (sum : HasPrimeSum g G)
    (big : 9 + log 2 ≤ A)
    (atInfinity : ∀ (σ : Qbar →+* ℂ) i, arch (σ (X i)) (σ (Y i)) ≤ A)
    (atFinite : ∀ (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val),
      ∃ u : ι → ℝ, (∀ i, Clean p (σ (X i)) (σ (Y i)) ∧
        Both p (σ (X i) / σ (Y i)) (u i)) ∧ Fintype.card ι * g p ≤ ∑ i, u i) :
    G ≤ A + square.delta + max 0 (log (4 * Fintype.card ι) + budget freq) := by
  choose a ha using fun i => IsAlgClosed.exists_pow_nat_eq (X i) (show 0<2 by decide)
  choose b hb using fun i => IsAlgClosed.exists_pow_nat_eq (Y i) (show 0<2 by decide)
  let a' (i : ι × Bool) := side (a i.1) i.2
  let b' (i : ι × Bool) := b i.1
  obtain ⟨w,hw⟩ := square.exists_root Qbar
  obtain ⟨R,mem,card,avoid,stable⟩ := envelope fam w
  have ab (i : ι × Bool) : a' i / b' i ∈ R := by
    apply mem i.1
    unfold a' b'
    rw [div_pow,side_pow,ha,hb]
  have cap : HasPrimeSum ram (log 2) := HasPrimeSum.two
  rw [←sum.eq]
  refine (global square w R a' b' freq A g ram hw stable avoid ab (by unfold freq; norm_num)
    sum.fin cap.fin ?_ ?_ (by rwa [cap.eq])).trans ?_
  · intro i σ
    have e := atInfinity σ i.1
    rw [arch,←ha,←hb,map_pow,map_pow,norm_pow,norm_pow,
      sqrt_sq (norm_nonneg _),sqrt_sq (norm_nonneg _)] at e
    unfold a' b'
    cases h : i.2 <;> simpa [n] using e
  · intro p σ
    obtain ⟨u,inp,ge⟩ := atFinite p σ
    choose f loc total using fun i =>
      pair_place σ (fam.x i) (fam.y i) (ha i) (hb i) (inp i).1 (inp i).2
    refine ⟨fun i => f i.1 i.2,fun i => loc i.1 i.2,?_⟩
    rw [Fintype.sum_prod_type]
    refine le_trans ?_ (Finset.sum_le_sum (fun i _ => total i))
    rw [← Finset.mul_sum, Fintype.card_prod, Fintype.card_bool]
    push_cast
    linarith only [ge]
  · have c_pos : 0 < R.card := Finset.card_pos.mpr ⟨_,ab (Classical.ofNonempty)⟩
    have c : (R.card:ℝ) ≤ 2 * (Fintype.card ι * 2 : ℝ) := by exact_mod_cast card
    simp only [n,Nat.cast_ofNat]
    gcongr
    linarith

end OAI.NumberTheory.Beal.Cyclic.Nine
