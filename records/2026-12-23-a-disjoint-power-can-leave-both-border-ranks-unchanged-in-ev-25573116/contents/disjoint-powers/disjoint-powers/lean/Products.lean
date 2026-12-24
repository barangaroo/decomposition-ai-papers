import Tensor

/-!
# Products at the flattening bound

Importantly, the factors of an approximating product may all be different.
A limit of any rescaled combination has each slice in the corresponding
slice space. This also applies to a normalized difference of products.
-/

noncomputable section
namespace DisjointPowers
open Finset Function
variable {d : ℕ} {X F : Type}

/-- Entries of an unrestricted product of order d. -/
def box [CommMonoid F] (q : D d → X → F) (p : D d → X) := ∏ i, q i (p i)

abbrev Factors (d : ℕ) (F : Type) := D d → Side d → F

def omitSlot [CommMonoid F] (e : D d) (q : Factors d F) (p : Word d) :=
  ∏ i ∈ univ.erase e, q i (p i)

theorem box_update [CommMonoid F] (e : D d) (q : Factors d F) (p : Word d)
    (a : Side d) : box q (update p e a) = q e a * omitSlot e q p := by
  rw [box,← mul_prod_erase _ _ (mem_univ e), update_self]
  congr 1
  exact prod_congr rfl fun i hi => by rw [update_of_ne (mem_erase.mp hi).1]

theorem box_div [DivisionCommMonoid F] (q : Factors d F) (a : D d → F)
    (p : Word d) : box (fun i b => q i b / a i) p = box q p / ∏ i, a i :=
  prod_div_distrib _ _

theorem Red.prod {ι : Type} {x : ι → K} {y : ι → ℂ} (s : Finset ι)
    (h : ∀ i ∈ s, Red (x i) (y i)) : Red (∏ i ∈ s, x i) (∏ i ∈ s, y i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using Red.one
  | @insert i t hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))

theorem Red.box {q : Factors d K} {u : Factors d ℂ} (h : ∀ i a, Red (q i a) (u i a))
    (p : Word d) : Red (DisjointPowers.box q p) (DisjointPowers.box u p) :=
  Red.prod _ fun i _ => h i (p i)

theorem diff_prod {ι : Type} [DecidableEq ι] (s : Finset ι)
    (x y : ι → K) (δ : K) (p v : ι → ℂ)
    (hx : ∀ i, Red (x i) (p i)) (hy : ∀ i, Red (y i) (p i))
    (hv : ∀ i, Red ((x i - y i)/δ) (v i)) :
    Red (((∏ i ∈ s, x i) - ∏ i ∈ s, y i) / δ)
      (∑ i ∈ s, v i * ∏ j ∈ s.erase i, p j) := by
  induction s using Finset.induction with
  | empty => simpa using Red.zero
  | @insert i t hi ih =>
    rw [prod_insert hi,prod_insert hi,sum_insert hi,erase_insert hi]
    have hs : (∑ j ∈ t, v j * ∏ l ∈ (insert i t).erase j, p l) =
        (∑ j ∈ t, v j * ∏ l ∈ t.erase j, p l) * p i := by
      rw [sum_mul]
      refine sum_congr rfl fun j hj => ?_
      rw [erase_insert_of_ne (show i ≠ j from fun he => hi (he.symm ▸ hj)),
        prod_insert (fun h => hi (mem_erase.mp h).2)]
      ring
    rw [hs,show (x i * (∏ j ∈ t, x j) - y i * (∏ j ∈ t, y j)) / δ =
      ((x i-y i)/δ) * (∏ j ∈ t, x j) +
      (((∏ j ∈ t, x j) - ∏ j ∈ t, y j)/δ) * y i by ring]
    exact ((hv i).mul (Red.prod _ fun j _ => hx j)).add (ih.mul (hy i))

def Allowed (w : Word d → ℂ) :=
  ∀ e a, ∃ y, ∀ p, w (update p e a) = act (slice e) y p

variable {J : Type} [Fintype J] {q : J → Factors d K} {c : J → K}

def Approx (q : J → Factors d K) (c : J → K) :=
  ∀ p, Red (act (fun j => box (q j)) c p) (T p)

theorem Approx.rescale (h : Approx q c) (u : J → D d → K) (hu : ∀ j i, u j i ≠ 0) :
    Approx (fun j i a => q j i a / u j i) (fun j => c j * ∏ i, u j i) := by
  intro p
  have e : act (fun j => box (fun i a => q j i a / u j i)) (fun j => c j * ∏ i, u j i) p =
      act (fun j => box (q j)) c p := by
    refine sum_congr rfl fun j _ => ?_
    dsimp only
    rw [box_div (q j) (u j) p,mul_assoc,mul_div_cancel₀ _ (prod_ne_zero_iff.mpr fun i _ => hu j i)]
  rw [e]
  exact h p

theorem Approx.rows (h : Approx q c) (e : D d) :
    Rep (slice e) (fun j => omitSlot e (q j)) := by
  intro a
  refine ⟨fun j => c j * q j e a, fun p => ?_⟩
  simpa only [act,slice,box_update,mul_assoc] using h (update p e a)

theorem Approx.nonzero (h : Approx q c) (hd : 4 ≤ d)
    (hc : Fintype.card (Side d) = Fintype.card J) (j : J) (i : D d) :
    ∃ a, q j i a ≠ 0 := by
  obtain ⟨e,he⟩ := other hd i
  obtain ⟨_,hp⟩ := T_pivots hd e
  obtain ⟨p,hp⟩ := ((h.rows e).free hp hc).nonzero j
  exact ⟨p i, prod_ne_zero_iff.mp hp i (by simp [he.symm])⟩

theorem Approx.allowed (h : Approx q c) (hd : 4 ≤ d)
    (hc : Fintype.card (Side d) = Fintype.card J)
    {w : Word d → ℂ} (x : J → K)
    (hx : ∀ p, Red (act (fun j => box (q j)) x p) (w p)) : Allowed w := by
  intro e a
  obtain ⟨_,hp⟩ := T_pivots hd e
  refine (h.rows e).reduced hp hc (fun j => x j * q j e a)
    (fun p => w (update p e a)) ?_
  intro p
  simpa only [act,box_update,mul_assoc] using hx (update p e a)

theorem Approx.limit (h : Approx q c) (hd : 4 ≤ d)
    (hc : Fintype.card (Side d) = Fintype.card J)
    (j : J) {u : Factors d ℂ} (hu : ∀ i a, Red (q j i a) (u i a)) :
    Allowed (box u) := by
  classical
  apply h.allowed hd hc (fun t => if t = j then 1 else 0)
  intro p
  rw [act_eval]
  exact Red.box hu p

def deriv (u v : Factors d ℂ) (p : Word d) : ℂ :=
  ∑ i, v i (p i) * ∏ j ∈ univ.erase i, u j (p j)

theorem Approx.tangent (h : Approx q c) (hd : 4 ≤ d)
    (hc : Fintype.card (Side d) = Fintype.card J) (j l : J)
    {u v : Factors d ℂ} {δ : K} (hj : ∀ i a, Red (q j i a) (u i a))
    (hl : ∀ i a, Red (q l i a) (u i a))
    (hv : ∀ i a, Red ((q j i a - q l i a)/δ) (v i a)) :
    Allowed (deriv u v) := by
  classical
  let f (i : J) := fun t => if t = i then (1:K) else 0
  apply h.allowed hd hc (fun t => (f j - f l) t / δ)
  intro p
  rw [act_div, act_sub]
  simp only [f,act_eval]
  exact diff_prod univ (fun i => q j i (p i)) (fun i => q l i (p i)) δ
    (fun i => u i (p i)) (fun i => v i (p i)) (fun i => hj i (p i))
    (fun i => hl i (p i)) (fun i => hv i (p i))

end DisjointPowers
