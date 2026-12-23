import Statement

/-!
# Rectangular partners and sums

These definitions keep the ordinary topology and allow the three index
types to be unrelated. In equal last formats they reduce definitionally
to the coordinates used in the explicit example.
-/
noncomputable section
namespace RankOneAddition
open Filter Topology

abbrev Three (I X Y : Type) := I → X × Y → ℂ

variable {I X Y J L N A C E : Type}

def sums3 (J : Type) [Fintype J] : Set (Three I X Y) :=
  {t | ∃ (a : I → J → ℂ) (x : J → X → ℂ) (y : J → Y → ℂ),
    ∀ i p, t i p = ∑ j, a i j * (x j p.1 * y j p.2)}

def le3 (t : Three I X Y) (n : ℕ) : Prop := t ∈ closure (sums3 (Fin n))
def eq3 (t : Three I X Y) (n : ℕ) : Prop := le3 t n ∧ ∀ m, le3 t m → n ≤ m

theorem square_formats (t : Tensor ℂ I X) (n : ℕ) : eq3 t n ↔ BorderEq t n := Iff.rfl

def simplex (a : I → ℂ) (x : X → ℂ) (y : Y → ℂ) : Three I X Y :=
  fun i p => a i * (x p.1 * y p.2)

def sum3 (t : Three I X Y) (s : Three A C E) : Three (I ⊕ A) (X ⊕ C) (Y ⊕ E) :=
  fun i p => match i, p.1, p.2 with
  | .inl i, .inl j, .inl k => t i (j,k)
  | .inr i, .inr j, .inr k => s i (j,k)
  | _, _, _ => 0

theorem cont_sum (t : Three I X Y) :
    Continuous (fun s : Three A C E => sum3 t s) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  rintro ⟨j,k⟩
  cases i <;> cases j <;> cases k <;>
    first | exact continuous_const | exact (continuous_apply _).comp (continuous_apply _)

theorem reindex3 [Fintype J] [Fintype L] (e : L ≃ J) :
    (sums3 J : Set (Three I X Y)) ⊆ sums3 L := by
  rintro a ⟨x,y,z,h⟩
  refine ⟨fun i l => x i (e l), y ∘ e, z ∘ e, fun i p => ?_⟩
  rw [h]
  exact (e.sum_comp (fun j => x i j * (y j p.1 * z j p.2))).symm

theorem sums3_add [Fintype J] [Fintype L] {s t : Three I X Y}
    (hs : s ∈ sums3 J) (ht : t ∈ sums3 L) : s+t ∈ sums3 (J ⊕ L) := by
  obtain ⟨a,b,c,ha⟩ := hs
  obtain ⟨x,y,z,hx⟩ := ht
  refine ⟨fun i => Sum.elim (a i) (x i),Sum.elim b y,Sum.elim c z, fun i p => ?_⟩
  rw [Pi.add_apply,Pi.add_apply,ha,hx,Fintype.sum_sum_type]
  rfl

theorem le3_add {s t : Three I X Y} {n m : ℕ} (hs : le3 s n)
    (ht : t ∈ sums3 (Fin m)) : le3 (s+t) (n+m) := by
  have h : Set.MapsTo (fun a => a+t) (sums3 (Fin n)) (sums3 (Fin (n+m))) :=
    fun _ ha => reindex3 finSumFinEquiv.symm (sums3_add ha ht)
  exact h.closure (continuous_id.add continuous_const) hs

theorem le3_zero {s : Three I X Y} (h : le3 s 0) : s = 0 := by
  have hz : (sums3 (Fin 0) : Set (Three I X Y)) ⊆ {0} := by
    rintro s ⟨x,y,z,hs⟩
    apply Set.mem_singleton_iff.mpr
    funext i p
    rw [hs]
    simp
  exact (closure_minimal hz isClosed_singleton) h

/-- The approximating products are separated before taking the closure.
The chosen first term may diverge along a sequence. -/
theorem split_head {s : Three I X Y} {n : ℕ} (h : s ∈ sums3 (Fin (n+1))) :
    ∃ a x y t, s = simplex a x y + t ∧ t ∈ sums3 (Fin n) := by
  obtain ⟨c,v,w,hc⟩ := h
  let t : Three I X Y := fun i p =>
    ∑ j : Fin n, c i j.succ * (v j.succ p.1 * w j.succ p.2)
  refine ⟨fun i => c i 0,v 0,w 0,t,?_,fun i j => c i j.succ,fun j => v j.succ,
    fun j => w j.succ,fun _ _ => rfl⟩
  funext i p
  rw [hc, Fin.sum_univ_succ]
  rfl

def pad (s : Three A C E) : Three (I ⊕ A) (X ⊕ C) (Y ⊕ E) :=
  sum3 0 s

theorem pad_sums [Fintype J] {s : Three A C E} (h : s ∈ sums3 J) :
    (pad s : Three (I ⊕ A) (X ⊕ C) (Y ⊕ E)) ∈ sums3 J := by
  obtain ⟨a,x,y,ha⟩ := h
  refine ⟨Sum.elim (fun _ => 0) a,fun j => Sum.elim (fun _ => 0) (x j),
    fun j => Sum.elim (fun _ => 0) (y j),?_⟩
  rintro (i|i) ⟨j|j,k|k⟩ <;> simp [pad,sum3,ha]

theorem sum_add (t : Three I X Y) (s v : Three A C E) :
    sum3 t (s+v) = sum3 t s + pad v := by
  funext i p
  obtain ⟨j,k⟩ := p
  cases i <;> cases j <;> cases k <;> simp [sum3,pad]

def takeIndex : I ⊕ A → Option I := Sum.elim some (fun _ => none)
def takeWeight (a : A → ℂ) : I ⊕ A → ℂ := Sum.elim (fun _ => 1) a

def push (a : A → ℂ) (x : C → ℂ) (y : E → ℂ) (t : Tensor ℂ (Option I) (Option X)) :
    Three (I ⊕ A) (X ⊕ C) (X ⊕ E) :=
  fun i p => takeWeight a i * (takeWeight x p.1 * takeWeight y p.2) *
    t (takeIndex i) (takeIndex p.1,takeIndex p.2)

theorem push_eq (a : A → ℂ) (x : C → ℂ) (y : E → ℂ) (t : Tensor ℂ I X) :
    push a x y (withScalar t) = sum3 t (simplex a x y) := by
  funext i p
  obtain ⟨j,k⟩ := p
  cases i <;> cases j <;> cases k <;> simp [push,withScalar,sum3,takeIndex,takeWeight,simplex]

theorem push_le (a : A → ℂ) (x : C → ℂ) (y : E → ℂ) (t : Tensor ℂ I X) {r : ℕ}
    (h : BorderLE (withScalar t) r) : le3 (sum3 t (simplex a x y)) r := by
  have hc : Continuous (push (I := I) (X := X) a x y) :=
    continuous_pi fun i => continuous_pi fun p =>
      continuous_const.mul ((continuous_apply _).comp (continuous_apply _))
  have hm : Set.MapsTo (push (I := I) (X := X) a x y)
      (SimpleSums (Fin r)) (sums3 (Fin r)) := by
    rintro B ⟨c,u,v,hc'⟩
    refine ⟨fun i j => takeWeight a i * c (takeIndex i) j,
      fun j k => takeWeight x k * u j (takeIndex k),
      fun j k => takeWeight y k * v j (takeIndex k), fun i p => ?_⟩
    simp only [push,hc',act,prod,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [← push_eq]
  exact hm.closure hc h

theorem partner_le (t : Tensor ℂ I X) {s : Three A C E} {m n : ℕ}
    (ht : BorderLE (withScalar t) (m+1)) (hs : le3 s (n+1)) :
    le3 (sum3 t s) (m+(n+1)) := by
  have hm : Set.MapsTo (sum3 t) (sums3 (Fin (n+1)) : Set (Three A C E))
      (closure (sums3 (Fin (m+(n+1))))) := by
    intro v hv
    obtain ⟨a,x,y,w,rfl,hw⟩ := split_head hv
    rw [sum_add,show m+(n+1) = (m+1)+n by omega]
    exact le3_add (push_le a x y t ht) (pad_sums hw)
  have hr := hm.closure (cont_sum t) hs
  rwa [closure_closure] at hr

end RankOneAddition
