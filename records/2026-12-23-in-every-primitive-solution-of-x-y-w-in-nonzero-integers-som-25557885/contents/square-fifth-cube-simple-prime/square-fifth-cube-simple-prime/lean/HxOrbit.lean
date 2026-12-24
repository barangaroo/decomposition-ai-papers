import HxPacket

/-! Adapted from the envelope and summation argument of openai/math,
d8a83e95f2784780115951f4e26343f0de305676,
lean/OAI/NumberTheory/Beal/Cyclic/FiberGlobal.lean, Apache License 2.0.
Here ratios can be permuted up to inversion. Retain a lower bound on content.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace OAI.NumberTheory.Beal.Cyclic.Nine.Simple

open Real Shape

variable {ι : Type}

structure Family (X Y : ι → Qbar) : Prop where
  x : ∀ i, X i ≠ 0
  y : ∀ i, Y i ≠ 0
  xy : ∀ i, X i ≠ Y i
  stable : ∀ (σ : Qbar →+* Qbar) i, ∃ j, σ (X i / Y i) = X j / Y j ∨ σ (X i / Y i) = (X j / Y j)⁻¹

variable {X Y : ι → Qbar}

private def OK (r : Qbar) := r ≠ 0 ∧ r ≠ 1 ∧ r ≠ -1

private lemma OK.inv {r : Qbar} (h : OK r) : OK r⁻¹ := by
  simp [OK, inv_eq_iff_eq_inv] at *
  exact h

private lemma Family.avoids (fam : Family X Y) (i : ι)
    {r : Qbar} (h : r ^ 2 = X i / Y i) : OK r := by
  have eq := (div_eq_iff (fam.y i)).mp h.symm
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · exact fam.x i (by simpa using eq)
  · exact fam.xy i (by simpa using eq)
  · exact fam.xy i (by simpa using eq)

private lemma envelope [Fintype ι] (fam : Family X Y) (w : Qbar) :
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
    let T := S ∪ S.image Inv.inv
    have inv (z : Qbar) (hz : z ∈ T) : z⁻¹ ∈ T := by
      simp only [T, Finset.mem_union,Finset.mem_image] at hz ⊢
      rcases hz with e|⟨s,h,rfl⟩
      · exact .inr ⟨_,e,rfl⟩
      · rw [inv_inv]
        exact .inl h
    have map (z : Qbar) (hz : z ∈ S) : σ z ∈ T := by
      obtain ⟨i,eq⟩ := (mem z).mp hz
      obtain ⟨j,h|h⟩ := fam.stable σ i
      · exact Finset.mem_union_left _ ((mem _).mpr ⟨j,by rw [←map_pow,eq,h]⟩)
      · rw [←inv_inv (σ z)]
        apply inv
        exact Finset.mem_union_left _ ((mem _).mpr ⟨j,by rw [inv_pow,←map_pow,eq,h,inv_inv]⟩)
    have app : σ r ∈ T := by
      simp only [Finset.mem_union, Finset.mem_image] at hr
      rcases hr with h|⟨z,h,rfl⟩
      · exact map _ h
      · rw [map_inv₀]
        exact inv _ (map _ h)
    exact ⟨fun _ => app,fun _ => inv _ app⟩

def arch (x y : ℂ) := log (‖x‖^((1:ℝ)/3) + ‖y‖^((1:ℝ)/3))

structure Bounded (p : Nat.Primes) (k : ℝ) (X Y : PadicAlgCl p.val) : Prop where
  clean : Clean p X Y
  left : VBound p.val X (k*ram p)
  right : VBound p.val Y (k*ram p)

lemma Bounded.pad {p : Nat.Primes} {s t X Y : PadicAlgCl p.val} {k : ℝ}
    (c : Bounded p k X Y) (hs : s^2=X) (ht : t^2=Y)
    (hx : X ≠ 0) (hy : Y ≠ 0) :
    k*ram p/3 ≤ hex.padMin s t ∧ hex.padMin s t ≤ ram p := by
  have A := vExact_padVal (show s ≠ 0 by rintro rfl; simp_all)
  have B := vExact_padVal (show t ≠ 0 by rintro rfl; simp_all)
  have S := A.pow 2
  have T := B.pow 2
  rw [hs,Nat.cast_ofNat] at S
  rw [ht,Nat.cast_ofNat] at T
  have H := (c.clean.pad hs ht hx hy).2
  simp only [padMin,n,Nat.cast_ofNat] at *
  constructor
  · have h : k*ram p/2 ≤ min (padVal s) (padVal t) :=
      le_min (by linarith [S.bound_iff.mp c.left]) (by linarith [T.bound_iff.mp c.right])
    linarith
  · linarith [ram_bounds p]

lemma pair_place {p : Nat.Primes} (σ : Qbar →+* PadicAlgCl p.val)
    {x y a b : Qbar} (hx : x ≠ 0) (hy : y ≠ 0)
    (ha : a^2=x) (hb : b^2=y)
    {g q k : ℝ} (c : Bounded p k (σ x) (σ y)) (h : Both p q (σ x / σ y) g) :
    ∃ f : Bool → ℝ, (∀ i, hex.Local p q (σ (side a i) / σ b) (f i) ∧
      hex.padMin (σ (side a i)) (σ b) ≤ ram p) ∧
      2*(g+k*ram p/3) ≤ ∑ i, (f i + hex.padMin (σ (side a i)) (σ b)) := by
  have d i := c.pad (s:=σ (side a i)) (t:=σ b)
      (by rw [←map_pow, side_pow, ha]) (by rw [←map_pow, hb])
      (((map_ne_zero σ).mpr) hx) (((map_ne_zero σ).mpr) hy)
  obtain ⟨l,r,hl,hr,sum⟩ := h (σ a/σ b) (by rw [div_pow,←map_pow,←map_pow,ha,hb])
  refine ⟨fun i => bif i then l else r,fun i => ⟨?_,(d i).2⟩,?_⟩
  · cases i
    · simpa [neg_div] using hr
    · exact hl
  · rw [Fintype.sum_bool]
    change 2*(g+k*ram p/3) ≤ (l+_) + (r+_)
    linarith only [sum,(d true).1,(d false).1]

lemma orbit_bound [Fintype ι] [Nonempty ι] (global : Global Shape.Local)
    (fam : Family X Y) (k : ℝ) {q : ℝ} (hq : 1 < q) {A G : ℝ} {g : Nat.Primes → ℝ} (sum : HasPrimeSum g G)
    (big : 9 + log 2 ≤ A)
    (atInfinity : ∀ (σ : Qbar →+* ℂ) i, arch (σ (X i)) (σ (Y i)) ≤ A)
    (atFinite : ∀ (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val),
      ∃ u : ι → ℝ, (∀ i, Bounded p k (σ (X i)) (σ (Y i)) ∧
        Both p q (σ (X i) / σ (Y i)) (u i)) ∧ Fintype.card ι * (g p - k*ram p/3) ≤ ∑ i, u i) :
    G ≤ A + hex.delta + max 0 (log (6 * Fintype.card ι) + budget q) := by
  choose a ha using fun i => IsAlgClosed.exists_pow_nat_eq (X i) (show 0<2 by decide)
  choose b hb using fun i => IsAlgClosed.exists_pow_nat_eq (Y i) (show 0<2 by decide)
  let a' (i : ι × Bool) := side (a i.1) i.2
  let b' (i : ι × Bool) := b i.1
  obtain ⟨w,hw⟩ := hex.exists_root Qbar
  obtain ⟨R,mem,card,avoid,stable⟩ := envelope fam w
  have ab (i : ι × Bool) : a' i / b' i ∈ R := by
    apply mem i.1
    unfold a' b'
    rw [div_pow,side_pow,ha,hb]
  have cap : HasPrimeSum ram (log 2) := HasPrimeSum.two
  rw [←sum.eq]
  refine (global hex w R a' b' q A g ram hw stable avoid ab hq
    sum.fin cap.fin ?_ ?_ (by rwa [cap.eq])).trans ?_
  · intro i σ
    have e := atInfinity σ i.1
    rw [arch,←ha,←hb,map_pow,map_pow,norm_pow,norm_pow,
      ← rpow_natCast_mul (norm_nonneg _),← rpow_natCast_mul (norm_nonneg _),
      Nat.cast_ofNat,show (2:ℝ)*(1/3)=2/3 by norm_num] at e
    unfold a' b'
    cases h : i.2 <;> simpa [n] using e
  · intro p σ
    obtain ⟨u,inp,ge⟩ := atFinite p σ
    choose f loc total using fun i =>
      pair_place σ (fam.x i) (fam.y i) (ha i) (hb i) (inp i).1 (inp i).2
    refine ⟨fun i => f i.1 i.2,fun i => loc i.1 i.2,?_⟩
    rw [Fintype.sum_prod_type]
    refine le_trans ?_ (Finset.sum_le_sum (fun i _ => total i))
    rw [← Finset.mul_sum, Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ, nsmul_eq_mul,
      Fintype.card_prod, Fintype.card_bool]
    push_cast
    linarith only [ge]
  · have c_pos : 0 < R.card := Finset.card_pos.mpr ⟨_,ab (Classical.ofNonempty)⟩
    have c : (R.card:ℝ) ≤ 2 * (Fintype.card ι * 2 : ℝ) := by exact_mod_cast card
    simp only [n,Nat.cast_ofNat]
    gcongr
    linarith

end OAI.NumberTheory.Beal.Cyclic.Nine.Simple
