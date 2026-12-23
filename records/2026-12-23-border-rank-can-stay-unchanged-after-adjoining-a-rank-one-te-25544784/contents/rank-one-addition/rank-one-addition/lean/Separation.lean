import Rigidity

/-!
# Transversality and distinct points

The chart has zero tangent intersection. If two product matrices over K
have the same point in this chart, normalize the joint difference of
the two pairs of factors by one of its entries. Specialization gives
a nonzero tangent vector in the forbidden intersection.
-/
noncomputable section
namespace RankOneAddition

theorem additive_rigidity (r : B → ℂ) (h : r 0 = 0)
    (e : ∀ i, r i + r i = r (near i) + r (far i)) (i : B) : r i = 0 := by
  have e0 : r 0 + r 0 = r 1 + r 8 := e 0
  have e8 : r 8 + r 8 = r 0 + r 6 := e 8
  have e6 : r 6 + r 6 = r 4 + r 8 := e 6
  have e4 : r 4 + r 4 = r 0 + r 2 := e 4
  have e2 : r 2 + r 2 = r 0 + r 5 := e 2
  have e5 : r 5 + r 5 = r 3 + r 8 := e 5
  have e1 : r 1 + r 1 = r 2 + r 7 := e 1
  have e7 : r 7 + r 7 = r 0 + r 5 := e 7
  have d1 : r 1 = -r 8 := by linear_combination 2*h - e0
  have d6 : r 6 = 2*r 8 := by linear_combination -e8 - h
  have d4 : r 4 = 3*r 8 := by linear_combination 2*d6 - e6
  have d2 : r 2 = 6*r 8 := by linear_combination 2*d4 - h - e4
  have d5 : r 5 = 12*r 8 := by linear_combination 2*d2 - h - e2
  have d3 : r 3 = 23*r 8 := by linear_combination 2*d5 - e5
  have d7 : r 7 = -8*r 8 := by linear_combination 2*d1 - d2 - e1
  have d8 : r 8 = 0 := by linear_combination (-1/28 : ℂ) * (e7 - 2*d7 + h + d5)
  fin_cases i <;> simp [h,d1,d2,d3,d4,d5,d6,d7,d8]

theorem tangent (g : G) (x y : Side → ℂ) (hx : x (left 0) = 0) (hy : y (left 0) = 0)
    (hw : InW (fun p => x p.1 * point g p.2 + point g p.1 * y p.2)) :
    (∀ i, x i = 0) ∧ (∀ i, y i = 0) := by
  have he : y = x := by
    funext i
    simpa only [hy,hx,point_lead,zero_mul,mul_zero,zero_add,add_zero,one_mul,mul_one]
      using hw.symm (left 0) i
  subst y
  let a := point g ∘ left
  have hn (i : B) : a i ≠ 0 := ch_ne _ _
  let r := fun i => x (left i) / a i
  have hval (i j : B) :
      x (left i) * a j + a i * x (left j) = (r i + r j) * (a i * a j) := by
    dsimp only [r]
    field_simp [hn]
  have hr (i) : r i + r i = r (near i) + r (far i) := by
    have hl : x (left i) * a i + a i * x (left i) =
        x (left (near i)) * a (far i) + a (near i) * x (left (far i)) :=
      hw.old _ _ _ _ (links i)
    have hp : a i * a i = a (near i) * a (far i) := (point_test g).edges i
    rw [hval,hval,← hp] at hl
    exact mul_right_cancel₀ (mul_ne_zero (hn i) (hn i)) hl
  have hz (i : Side) : x i = 0 := by
    cases i with
    | inl j =>
      have h0 : r 0 = 0 := by simp [r,hx]
      have hh := additive_rigidity r h0 hr j
      exact (div_eq_zero_iff.mp hh).resolve_right (hn j)
    | inr j =>
      have hm := hw.mixed 0 j
      change x (right j) = 0
      simpa only [hx,point_lead,zero_mul,zero_add,one_mul] using hm
  exact ⟨hz,hz⟩

abbrev Factors := Slot → Side → K

variable {L D : Factors}

theorem Rep.inW (h : Rep T (prod L D)) (j : Slot) (s : K)
    (m : Side × Side → ℂ) (hr : ∀ p, Red (s * (L j p.1 * D j p.2)) (m p)) : InW m := by
  apply h.reduced piv rfl (fun k => if k = j then s else 0)
  intro p
  simpa [act,prod] using hr p

/-- An individual term can be put in the leading chart. Both vectors
are normalized independently, before using symmetry in the limit. -/
theorem chart (h : Rep T (prod L D)) (j : Slot) :
    L j (left 0) ≠ 0 ∧ D j (left 0) ≠ 0 ∧
      ∃ g, (∀ i, Red (L j i / L j (left 0)) (point g i)) ∧
        ∀ i, Red (D j i / D j (left 0)) (point g i) := by
  obtain ⟨⟨i,k⟩,hn⟩ := (h.free piv rfl).nonzero j
  obtain ⟨hl,hd⟩ := mul_ne_zero_iff.mp (show L j i * D j k ≠ 0 from hn)
  obtain ⟨a,ha,x,hxa,hrx⟩ := Red.normalize _ ⟨i,hl⟩
  obtain ⟨c,hc,y,hyc,hry⟩ := Red.normalize _ ⟨k,hd⟩
  have hw : InW (fun p => x p.1 * y p.2) := by
    apply h.inW j ((L j a * D j c)⁻¹)
    intro p
    have he : (L j a * D j c)⁻¹ * (L j p.1 * D j p.2) =
        L j p.1 / L j a * (D j p.2 / D j c) := by
      rw [div_mul_div_comm,div_eq_mul_inv,mul_comm]
    rw [he]
    exact (hrx _).mul (hry _)
  obtain ⟨hx,hy⟩ := lead hw ⟨a,hxa ▸ one_ne_zero⟩ ⟨c,hyc ▸ one_ne_zero⟩
  have hl' : L j (left 0) ≠ 0 :=
    mt (fun hh => by rw [hh,zero_div]) ((hrx (left 0)).ne hx)
  have hd' : D j (left 0) ≠ 0 :=
    mt (fun hh => by rw [hh,zero_div]) ((hry (left 0)).ne hy)
  let x' := fun i => x i / x (left 0)
  let y' := fun i => y i / y (left 0)
  have hx' (q) : Red (L j q / L j (left 0)) (x' q) := by
    have ht := (hrx q).div (hrx (left 0)) hx
    rwa [div_div_div_cancel_right₀ ha] at ht
  have hy' (q) : Red (D j q / D j (left 0)) (y' q) := by
    have ht := (hry q).div (hry (left 0)) hy
    rwa [div_div_div_cancel_right₀ hc] at ht
  have hw' : InW (fun p => x' p.1 * y' p.2) := by
    apply h.inW j ((L j (left 0) * D j (left 0))⁻¹)
    intro p
    have ht := (hx' p.1).mul (hy' p.2)
    rwa [div_mul_div_comm,div_eq_mul_inv,mul_comm] at ht
  obtain ⟨g,hg,hg'⟩ := classify hw' (div_self hx) (div_self hy)
  exact ⟨hl',hd',g,hg ▸ hx',hg' ▸ hy'⟩

def Chart (L D : Factors) (f : Slot → G) :=
  (∀ j, L j (left 0) = 1) ∧ (∀ j, D j (left 0) = 1) ∧
  (∀ j i, Red (L j i) (point (f j) i)) ∧ (∀ j i, Red (D j i) (point (f j) i))

theorem to_chart (h : Rep T (prod L D)) : ∃ A E f, Rep T (prod A E) ∧ Chart A E f := by
  have hl j := (chart h j).1
  have hd j := (chart h j).2.1
  choose f hf using fun j => (chart h j).2.2
  refine ⟨fun j i => L j i / L j (left 0), fun j i => D j i / D j (left 0), f, ?_,
    fun j => div_self (hl j), fun j => div_self (hd j), fun j => (hf j).1, fun j => (hf j).2⟩
  have ha := h.scale (fun j => (L j (left 0) * D j (left 0))⁻¹)
    (fun j => inv_ne_zero (mul_ne_zero (hl j) (hd j)))
  convert ha using 1
  funext j p
  simp only [prod]
  rw [div_mul_div_comm,div_eq_mul_inv,mul_comm]

theorem distinct {f : Slot → G} (h : Rep T (prod L D)) (hc : Chart L D f) :
    Function.Injective f := by
  obtain ⟨hl, hd, rl, rd⟩ := hc
  intro j k he
  by_contra hne
  let diff : Side ⊕ Side → K := Sum.elim (fun i => L j i - L k i) (fun i => D j i - D k i)
  have nonzero : ∃ i, diff i ≠ 0 := by
    by_contra! hh
    have hL (i) : L j i = L k i := sub_eq_zero.mp (hh (.inl i))
    have hD (i) : D j i = D k i := sub_eq_zero.mp (hh (.inr i))
    let a : Slot → K := fun t => (if t = j then 1 else 0) - (if t = k then 1 else 0)
    have hz (p) : act (prod L D) a p = 0 := by
      simp [act,a,sub_mul,Finset.sum_sub_distrib,prod,hL,hD]
    have hv := h.free piv rfl a hz j
    simp [a,hne] at hv
  obtain ⟨l, _, d, hdl, hr⟩ := Red.normalize diff nonzero
  let dx := fun i => d (.inl i)
  let dy := fun i => d (.inr i)
  have hdx (i) : Red ((L j i - L k i) / diff l) (dx i) := hr (.inl i)
  have hdy (i) : Red ((D j i - D k i) / diff l) (dy i) := hr (.inr i)
  have hx0 : dx (left 0) = 0 := by
    have ht := hdx (left 0)
    rw [hl,hl,sub_self,zero_div] at ht
    exact ht.unique Red.zero
  have hy0 : dy (left 0) = 0 := by
    have ht := hdy (left 0)
    rw [hd,hd,sub_self,zero_div] at ht
    exact ht.unique Red.zero
  have hw : InW (fun p => dx p.1 * point (f k) p.2 + point (f k) p.1 * dy p.2) := by
    let a : Slot → K := fun t =>
      (if t = j then (diff l)⁻¹ else 0) - (if t = k then (diff l)⁻¹ else 0)
    apply h.reduced piv rfl a
    intro p
    have eq : act (prod L D) a p =
        (L j p.1 - L k p.1) / diff l * D j p.2 + L k p.1 * ((D j p.2 - D k p.2) / diff l) := by
      simp [act,a,sub_mul,Finset.sum_sub_distrib,prod,div_eq_mul_inv]
      ring
    rw [eq]
    have ht := rd j p.2
    rw [he] at ht
    exact ((hdx p.1).mul ht).add ((rl k p.1).mul (hdy p.2))
  obtain ⟨hx,hy⟩ := tangent _ dx dy hx0 hy0 hw
  have dz : d l = 0 := by
    cases l with
    | inl i => exact hx i
    | inr i => exact hy i
  exact one_ne_zero (hdl.symm.trans dz)

theorem all_but_one (h : Rep T (prod L D)) :
    ∃ (A E : Factors) (P : Puncture), Rep T (prod A E) ∧ Chart A E P.idx := by
  obtain ⟨A,E,f,hf,hc⟩ := to_chart h
  obtain ⟨m,hm⟩ := get_puncture f
  exact ⟨A,E,⟨f,m,distinct hf hc,hm⟩,hf,hc⟩

end RankOneAddition
