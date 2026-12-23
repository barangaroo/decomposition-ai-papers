import Partner

/-!
# Flattening lower bound and exact partner formula

A first-mode flattening of rank r supplies r independent slices. Their
independence survives over the field of germs and gives a lower bound on
the size of every approximation. This bound adds under direct sums.
-/
noncomputable section
namespace RankOneAddition
open Filter Topology

variable {A C E I X Y J : Type}

/-- A selected family of independent slices, indexed by a finite set of size r. -/
def HasSlices (s : Three A C E) (r : ℕ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (f : J → A), Fintype.card J = r ∧ Free (s ∘ f)

def flat (s : Three A C E) := Module.finrank ℂ (Submodule.span ℂ (Set.range s))

theorem maximal_slices (s : Three A C E) [Fintype A] : HasSlices s (flat s) := by
  classical
  obtain ⟨b,hb,hspan,hind⟩ := exists_linearIndependent ℂ (Set.range s)
  let _ := ((Set.finite_range s).subset hb).fintype
  choose f hf using fun j : b => show ∃ i, s i = j.1 from hb j.2
  refine ⟨b,inferInstance,f,?_,?_⟩
  · have hfin := finrank_span_eq_card hind
    rw [Subtype.range_val,hspan] at hfin
    exact hfin.symm
  · intro x hx
    apply Fintype.linearIndependent_iff.mp hind x
    funext p
    have he : s ∘ f = Subtype.val := funext hf
    rw [← he]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    exact hx p

theorem HasSlices.addT {s : Three A C E} {n} (h : HasSlices s n) :
    HasSlices (sum3 T s) (27+n) := by
  obtain ⟨J,inst,f,hj,hf⟩ := h
  let g := Sum.map (id : Slot → Slot) f
  refine ⟨Slot ⊕ J,inferInstance,g,by rw [Fintype.card_sum,num_slot,hj],?_⟩
  intro x hx
  have h1 (p) : act T (x ∘ Sum.inl) p = 0 := by
    have ht := hx (.inl p.1,.inl p.2)
    simpa only [act,Fintype.sum_sum_type,Function.comp_apply,g,Sum.map_inl,Sum.map_inr,
      id_eq,sum3,mul_zero,Finset.sum_const_zero,add_zero,Prod.mk.eta] using ht
  have h2 (p) : act (s ∘ f) (x ∘ Sum.inr) p = 0 := by
    have ht := hx (.inr p.1,.inr p.2)
    simpa only [act,Fintype.sum_sum_type,Function.comp_apply,g,Sum.map_inl,Sum.map_inr,
      id_eq,sum3,mul_zero,Finset.sum_const_zero,zero_add,Prod.mk.eta] using ht
  rintro (i|j)
  · exact piv.free _ h1 i
  · exact hf _ h2 j

theorem HasSlices.loop {s : Three A C E} {n} (h : HasSlices s n) (k : ℕ) :
    HasSlices (copies s k) (27*k+n) := by
  induction k with
  | zero => rw [mul_zero,zero_add]; exact h
  | succ k ih =>
    rw [show 27*(k+1)+n = 27+(27*k+n) by omega]
    exact ih.addT

theorem HasSlices.bound [Fintype A] [Fintype C] [Fintype E]
    {t : Three A C E} {n m} (h : HasSlices t n) (ht : le3 t m) : n ≤ m := by
  obtain ⟨J,inst,f,rfl,hf⟩ := h
  obtain ⟨s,hs,hl⟩ := mem_closure_iff_seq_limit.mp ht
  change ∀ l, ∃ (a : A → Fin m → ℂ) (x : Fin m → C → ℂ) (y : Fin m → E → ℂ),
    ∀ i p, s l i p = ∑ j, a i j * (x j p.1 * y j p.2) at hs
  choose a x y ha using hs
  let V := fun (i : J) j => seq (fun l => a l (f i) j)
  let Q := fun j (p : C × E) => seq (fun l => x l j p.1 * y l j p.2)
  have hmov (i : J) (p : C × E) : Red (act Q (V i) p) (t (f i) p) := by
    have hend := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hl (f i)) p
    have hv : Red (seq (fun l => s l (f i) p)) (t (f i) p) :=
      Germ.coe_tendsto.mpr (hend.mono_left (Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite))
    have eq : (fun l => s l (f i) p) =
        ∑ j, (fun l => a l (f i) j) * (fun l => x l j p.1 * y l j p.2) := by
      funext l
      simp only [ha, Finset.sum_apply,Pi.mul_apply]
    rw [eq, map_sum] at hv
    simp only [map_mul] at hv
    exact hv
  have hfree : Free V := by
    intro c hc
    apply (hf.move (A := fun i => act Q (V i)) hmov) c
    intro p
    rw [act_assoc]
    unfold act at hc ⊢
    simp [hc]
  simpa only [Module.finrank_pi,Fintype.card_fin] using
    LinearMap.finrank_le_finrank_of_injective hfree.inj

@[instance_reducible] def copiesFinite (I J : Type) [Fintype I] [Fintype J] : (k : ℕ) → Fintype (Copies I J k)
  | 0 => inferInstanceAs (Fintype J)
  | k+1 =>
    let _ : Fintype (Copies I J k) := copiesFinite I J k
    inferInstanceAs (Fintype (I ⊕ Copies I J k))

theorem copies_flat [Fintype A] [Fintype C] [Fintype E] (s : Three A C E)
    (hne : s ≠ 0) (r : ℕ) (hs : eq3 s r) (hr : flat s = r) (k : ℕ) :
    eq3 (copies s k) (27*k+r) := by
  have hp : 0 < r := Nat.pos_of_ne_zero fun he =>
    hne (le3_zero (he ▸ hs.1 : le3 s 0))
  refine ⟨copies_upper hp hs.1 k, fun m hm => ?_⟩
  let _ := copiesFinite Slot A k
  let _ := copiesFinite Side C k
  let _ := copiesFinite Side E k
  have hv := (maximal_slices s).loop k
  rw [hr] at hv
  exact hv.bound hm

end RankOneAddition
