import Lower

/-! # Border rank as membership in a closure of sums of products -/

noncomputable section
namespace DisjointPowers
open Filter Topology Finset
variable {d : ℕ} {X Y R : Type} [CommSemiring R] [TopologicalSpace R]

abbrev ArrayD (d : ℕ) (X R : Type) := (D d → X) → R
abbrev Big (d : ℕ) := Option (Side d)

def Symmetric (A : ArrayD d X R) : Prop :=
  ∀ p (σ : Equiv.Perm (D d)), A (p ∘ σ) = A p

def Sums (d : ℕ) (X R : Type) [CommSemiring R] (n : ℕ) : Set (ArrayD d X R) :=
  {v | ∃ q : Fin n → D d → X → R, ∀ p, v p = ∑ j, ∏ i, q j i (p i)}

def Powers (d : ℕ) (X R : Type) [CommSemiring R] (n : ℕ) : Set (ArrayD d X R) :=
  {v | ∃ q : Fin n → X → R, ∀ p, v p = ∑ j, ∏ i, q j (p i)}

def Weighted (d : ℕ) (X R : Type) [CommSemiring R] (n : ℕ) : Set (ArrayD d X R) :=
  {v | ∃ (w : Fin n → R) (q : Fin n → X → R), ∀ p, v p = ∑ j, w j * ∏ i, q j (p i)}

def Ordinary (A : ArrayD d X R) (n : ℕ) : Prop := A ∈ closure (Sums d X R n)
def Waring (A : ArrayD d X R) (n : ℕ) : Prop := A ∈ closure (Powers d X R n)
def Signed (A : ArrayD d X R) (n : ℕ) : Prop := A ∈ closure (Weighted d X R n)

variable {A : ArrayD d X R} {n : ℕ}

theorem Waring.ordinary (h : Waring A n) : Ordinary A n := by
  refine closure_mono ?_ h
  rintro t ⟨q,ht⟩
  exact ⟨fun j _ => q j, ht⟩

theorem Signed.ordinary (hd : 4 ≤ d) (h : Signed A n) : Ordinary A n := by
  refine closure_mono ?_ h
  rintro t ⟨w,q,ht⟩
  let e := first hd
  refine ⟨fun j i x => (if i = e then w j else 1) * q j x,?_⟩
  intro p
  simp only [ht,prod_mul_distrib,prod_ite_eq',mem_univ,↓reduceIte]

theorem Ordinary.restrict (h : Ordinary A n) (f : Y → X) :
    Ordinary (fun p => A (f ∘ p)) n := by
  let g : ArrayD d X R → ArrayD d Y R := fun t p => t (f ∘ p)
  have hm : Set.MapsTo g (Sums d X R n) (Sums d Y R n) := by
    rintro t ⟨q,ht⟩
    exact ⟨fun j i => q j i ∘ f,fun p => ht (f ∘ p)⟩
  exact hm.closure (continuous_pi fun _ => continuous_apply _) h

theorem Waring.restrict (h : Waring A n) (f : Y → X) :
    Waring (fun p => A (f ∘ p)) n := by
  let g : ArrayD d X R → ArrayD d Y R := fun t p => t (f ∘ p)
  have hm : Set.MapsTo g (Powers d X R n) (Powers d Y R n) := by
    rintro t ⟨q,ht⟩
    exact ⟨fun j => q j ∘ f,fun p => ht (f ∘ p)⟩
  exact hm.closure (continuous_pi fun _ => continuous_apply _) h

theorem Signed.restrict (h : Signed A n) (f : Y → X) :
    Signed (fun p => A (f ∘ p)) n := by
  let g : ArrayD d X R → ArrayD d Y R := fun t p => t (f ∘ p)
  have hm : Set.MapsTo g (Weighted d X R n) (Weighted d Y R n) := by
    rintro t ⟨w,q,ht⟩
    exact ⟨w,fun j => q j ∘ f,fun p => ht (f ∘ p)⟩
  exact hm.closure (continuous_pi fun _ => continuous_apply _) h

theorem Ordinary.lower (hd : 4 ≤ d) (h : Ordinary (d := d) T n) :
    Fintype.card (Lab d) ≤ n := by
  obtain ⟨t,ht,hl⟩ := mem_closure_iff_seq_limit.mp h
  change ∀ k, ∃ q : Fin n → D d → Side d → ℂ, ∀ p, t k p = ∑ j, ∏ i, q j i (p i) at ht
  choose q hq using ht
  let Q (j : Fin n) : Factors d K := fun i a => seq fun k => q k j i a
  have ha : Approx Q (fun _ => 1) := by
    intro p
    have hred : Red (seq (fun k => t k p)) (T p) :=
      Germ.coe_tendsto.mpr ((tendsto_pi_nhds.mp hl p).mono_left
        (Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite))
    have eq : (fun k => t k p) = ∑ j, ∏ i, (fun k => q k j i (p i)) := by
      funext k
      simp only [Finset.sum_apply,Finset.prod_apply,hq]
    simpa only [eq,map_sum,map_prod,act,one_mul,Q,box] using hred
  simpa only [Fintype.card_fin] using ha.lower hd

/-- A scalar in a disjoint coordinate. A mixed tuple has value zero. -/
def plus (p : D d → Big d) : ℂ :=
  if ∃ i, p i = none then (if ∀ i, p i = none then 1 else 0)
  else T (fun i => (p i).getD (.inl 0))

theorem plus_old (p : Word d) : plus (some ∘ p) = T p := by simp [plus]

theorem plus_none (hd : 4 ≤ d) (p : D d → Big d) (h : ∀ i, p i = none) :
    plus p = 1 := by
  rw [plus,ite_eq_left (show ∃ i, p i = none from ⟨first hd,h _⟩),ite_eq_left h]

theorem plus_mixed (p : D d → Big d) (h : ∃ i, p i = none) (h' : ∃ i, p i ≠ none) :
    plus p = 0 := by
  rw [plus,ite_eq_left h,ite_eq_right (not_forall.mpr h')]

theorem plus_bit (p : D d → Big d) : plus p = 0 ∨ plus p = 1 := by
  unfold plus
  split
  · split <;> simp
  exact T_bit _

theorem plus_symm (d : ℕ) : Symmetric (d := d) plus := by
  intro p σ
  have eh : (∃ i, (p ∘ σ) i = none) ↔ ∃ i, p i = none :=
    (σ.surjective.exists (p := fun i => p i = none)).symm
  have ah : (∀ i, (p ∘ σ) i = none) ↔ ∀ i, p i = none :=
    (σ.surjective.forall (p := fun i => p i = none)).symm
  unfold plus
  simp only [eh,ah,show (fun i => ((p ∘ σ) i).getD (.inl 0)) =
      (fun i => (p i).getD (.inl 0)) ∘ σ from rfl, T_symm]

theorem plus_lower (hd : 4 ≤ d) (h : Ordinary (d := d) plus n) :
    Fintype.card (Lab d) ≤ n := by
  have g := h.restrict some
  simp only [plus_old] at g
  exact g.lower hd

end DisjointPowers
