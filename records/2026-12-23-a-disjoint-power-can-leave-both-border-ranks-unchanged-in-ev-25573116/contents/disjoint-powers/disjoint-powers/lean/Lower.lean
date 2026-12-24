import Tangents

/-!
# The obstruction for arbitrary products

Normalize each factor independently, then use a canonical unit entry at each
label. Repeating a label gives a nonzero tangent. Distinct labels already
give linearly independent products on old words, where the target vanishes.
-/

noncomputable section
namespace DisjointPowers
open Finset Function
variable {d : ℕ} {J : Type} [Fintype J] {q : J → Factors d K} {c : J → K}

def base (S : Lab d) : B d := S.property.choose

theorem base_mem (S : Lab d) : base S ∈ S.val := S.property.choose_spec

theorem Approx.charts (h : Approx q c) (hd : 4 ≤ d)
    (hc : Fintype.card (Side d) = Fintype.card J) :
    ∃ (Q : J → Factors d K) (C : J → K) (L : J → Lab d),
      Approx Q C ∧ (∀ j i, Q j i (.inl (base (L j))) = 1) ∧
      ∀ j i a, Red (Q j i a) (pt (L j) a) := by
  choose b hb u hu hr using fun j i => Red.normalize (q j i) (h.nonzero hd hc j i)
  let Q (j : J) : Factors d K := fun i a => q j i a / q j i (b j i)
  have hQ := h.rescale (fun j i => q j i (b j i)) hb
  have hn (j : J) (i : D d) : ∃ a, u j i a ≠ 0 := ⟨b j i,by simp [hu]⟩
  choose a ha using fun j => (hQ.limit hd hc j (hr j)).chart hd (hn j)
  let Q' (j : J) : Factors d K := fun i t => Q j i t / Q j i (.inl (a j))
  let u' (j : J) : Factors d ℂ := fun i t => u j i t / u j i (.inl (a j))
  have hQ' := hQ.rescale (fun j i => Q j i (.inl (a j)))
    (fun j i => (hr j i _).ne (ha j i))
  have hr' (j : J) (i : D d) (t : Side d) : Red (Q' j i t) (u' j i t) :=
    (hr j i t).div (hr j i _) (ha j i)
  choose L hL using fun j => (hQ'.limit hd hc j (hr' j)).classify hd (a j)
    (fun i => div_self (ha j i))
  have hunit (j : J) (i : D d) : Red (Q' j i (.inl (base (L j)))) 1 := by
    simpa only [hL,pt,base_mem,↓reduceIte] using hr' j i (.inl (base (L j)))
  have hnon (j : J) (i : D d) := (hunit j i).ne one_ne_zero
  refine ⟨_,_,L,hQ'.rescale (fun j i => Q' j i (.inl (base (L j)))) hnon,
    fun j i => div_self (hnon j i),?_⟩
  intro j i t
  have he := (hr' j i t).div (hunit j i) one_ne_zero
  rw [hL,div_one] at he
  exact he

theorem Approx.distinct (h : Approx q c) (hd : 4 ≤ d)
    (hc : Fintype.card (Side d) = Fintype.card J)
    {L : J → Lab d} (hbase : ∀ j i, q j i (.inl (base (L j))) = 1)
    (hp : ∀ j i a, Red (q j i a) (pt (L j) a)) : Injective L := by
  intro j l he
  by_contra hn
  let x (z : D d × Side d) := q j z.1 z.2 - q l z.1 z.2
  have hx : ∃ z, x z ≠ 0 := by
    by_contra! hx
    have hq : q j = q l := funext fun i => funext fun a => sub_eq_zero.mp (hx (i,a))
    let e := first hd
    obtain ⟨p,hpiv⟩ := T_pivots hd e
    have hf := ((h.rows e).free hpiv hc).inj
    classical
    let f (t : J) := fun r => if r = t then (1:K) else 0
    have hh : f j = f l := by
      apply hf
      funext t
      change act _ _ _ = act _ _ _
      simp only [f,act_eval,hq]
    simpa [f,hn] using congrFun hh j
  obtain ⟨k,_,y,hy,hr⟩ := Red.normalize x hx
  let v : Factors d ℂ := fun i a => y (i,a)
  have hv (i : D d) : v i (.inl (base (L j))) = 0 := by
    have hh := hr (i,.inl (base (L j)))
    have hl (i : D d) : q l i (.inl (base (L j))) = 1 := he.symm ▸ hbase l i
    simp only [x,hbase,hl,sub_self,zero_div] at hh
    exact hh.unique Red.zero
  have hg (i : D d) (a : Side d) : Red (q l i a) (point (L j) i a) := by
    rw [he]; exact hp l i a
  have ht := h.tangent hd hc j l (u := point (L j)) (v := v) (δ := x k)
    (hp j) hg (fun i a => hr (i,a))
  exact one_ne_zero (hy.symm.trans (tangent_zero hd (base_mem _) hv ht k.1 k.2))

def old (f : D d → B d) : Word d := fun i => .inl (f i)

theorem box_old (S : Lab d) (f : D d → B d) :
    box (point S) (old f) = if univ.image f ⊆ S.val then 1 else 0 := by
  simp [box,point,pt,old,prod_boole,image_subset_iff]

theorem old_free {L : J → Lab d} (hL : Injective L)
    (hc : Fintype.card J < Fintype.card (Lab d)) :
    Free (fun j f => box (point (L j)) (old f)) := by
  intro x hx
  apply label_free hL hc x
  intro A hA
  have hcA : A.val.card ≤ d := by
    by_contra! hn
    apply hA
    exact Subtype.ext (eq_of_subset_of_card_le (subset_univ _) (by simpa [top] using hn))
  obtain ⟨f,hf⟩ := realize univ A.val A.property (by simpa using hcA)
  simpa only [act,box_old,hf,mul_ite,mul_one,mul_zero] using hx f

theorem Approx.lower (h : Approx q c) (hd : 4 ≤ d) :
    Fintype.card (Lab d) ≤ Fintype.card J := by
  let e := first hd
  obtain ⟨p,hp⟩ := T_pivots hd e
  have hbound := (h.rows e).size hp
  have hs := num_side (d := d) (by omega)
  by_contra! hlt
  have hc : Fintype.card (Side d) = Fintype.card J := by omega
  obtain ⟨Q,C,L,hQ,hb,hr⟩ := h.charts hd hc
  have hinj := hQ.distinct hd hc hb hr
  have hf := old_free hinj hlt
  have hx (f : D d → B d) : Red (act (fun j g => box (Q j) (old g)) C f) 0 := by
    have he := hQ (old f)
    rw [T_old (p := old f) (fun i => ⟨_,rfl⟩)] at he
    exact he
  have hC := hf.reduce_zero (A := fun j f => box (Q j) (old f))
    (fun j f => Red.box (u := point (L j)) (hr j) (old f)) C hx
  have hz (w : Word d) : T w = 0 := by
    have he := Red.act (A := fun j => box (Q j)) (a := fun j => box (point (L j)))
      (fun j => Red.box (hr j)) hC w
    simp only [act,zero_mul,sum_const_zero] at he
    exact (hQ w).unique he
  let t : Side d := .inl 0
  have h1 : T (update (p t) e t) = 1 := by simpa only [ite_true,↓reduceIte,slice] using hp t t
  exact one_ne_zero (h1.symm.trans (hz _))

end DisjointPowers

