import Characters
import Mathlib.Tactic.LinearCombination

/-!
# Rigidity of the rank-one locus

Nine equalities of frequencies suffice. First propagate nonvanishing,
then eliminate on the chart, and check the linearization independently.
-/
noncomputable section
namespace RankOneAddition

def InW (m : Side × Side → ℂ) := ∃ y, ∀ p, m p = act T y p

def squareTest (v : B → ℂ) :=
  ∀ i j k l, b i + b j = b k + b l → v i * v j = v k * v l

def near : B → B := ![1,2,0,2,0,3,4,0,0]
def far : B → B := ![8,7,5,5,2,8,8,5,6]

theorem links : ∀ i, b i + b i = b (near i) + b (far i) := by decide

variable {w : Side × Side → ℂ} {v : B → ℂ}

theorem InW.symm (h : InW w) (i j) : w (i,j) = w (j,i) := by
  obtain ⟨y,hy⟩ := h
  rw [hy,hy,block_symm]

theorem InW.old (h : InW w) (i j k l) (he : b i + b j = b k + b l) :
    w (left i,left j) = w (left k,left l) := by
  obtain ⟨y,hy⟩ := h
  rw [hy,hy,oldval,oldval,he]

theorem InW.mixed (h : InW w) (i j) : w (left i,right j) = 0 := by
  obtain ⟨y,hy⟩ := h
  rw [hy,lrval]

theorem InW.pencil_zero {x y : Side → ℂ} (h : InW (fun p => x p.1 * y p.2))
    (i j : R) : x (right i) * y (right j) = 0 := by
  obtain ⟨d, hd⟩ := h
  apply pencil_no_product (fun k => d (.inr k)) (x ∘ right) (y ∘ right) _ i j
  exact fun k l => (hd (right k,right l)).trans (penval d k l)

theorem squareTest.edges (h : squareTest v) (i : B) :
    v i * v i = v (near i) * v (far i) := h _ _ _ _ (links i)

theorem squareTest.first (h : squareTest v) (hn : ∃ i, v i ≠ 0) : v 0 ≠ 0 := by
  have one (i k l : B) (he : b i + b i = b k + b l) (hk : v k = 0 ∨ v l = 0) :
      v i = 0 := by
    have hv := (h _ _ _ _ he).trans (mul_eq_zero.mpr hk)
    exact (mul_eq_zero.mp hv).elim id id
  intro e0
  have e2 := one 2 0 5 (links 2) (.inl e0)
  have e4 := one 4 0 2 (links 4) (.inl e0)
  have e7 := one 7 0 5 (links 7) (.inl e0)
  have e8 := one 8 0 6 (links 8) (.inl e0)
  have e1 := one 1 2 7 (links 1) (.inl e2)
  have e3 := one 3 2 5 (links 3) (.inl e2)
  have e5 := one 5 3 8 (links 5) (.inr e8)
  have e6 := one 6 4 8 (links 6) (.inl e4)
  obtain ⟨i,hi⟩ := hn
  apply hi
  fin_cases i <;> assumption

theorem squareTest.nonzero (h : squareTest v) (h0 : v 0 ≠ 0) (i : B) : v i ≠ 0 := by
  have both (i : B) (hi : v i ≠ 0) : v (near i) ≠ 0 ∧ v (far i) ≠ 0 := by
    rw [← mul_ne_zero_iff, ← h.edges]
    exact mul_ne_zero hi hi
  obtain ⟨h1,h8⟩ := both 0 h0
  obtain ⟨h2,h7⟩ := both 1 h1
  have h6 := (both 8 h8).2
  have h4 := (both 6 h6).1
  have h5 := (both 2 h2).2
  have h3 := (both 5 h5).1
  fin_cases i <;> assumption

/-- Symmetry forces proportionality before either leading entry is known nonzero. -/
theorem lead {x y : Side → ℂ} (h : InW (fun p => x p.1 * y p.2))
    (hx : ∃ i, x i ≠ 0) (hy : ∃ j, y j ≠ 0) :
    x (left 0) ≠ 0 ∧ y (left 0) ≠ 0 := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨c, hc⟩ := hy
  have hs (i j) : x i * y j = x j * y i := h.symm i j
  have hya := (mul_ne_zero_iff.mp (show x c * y a ≠ 0 from (hs a c) ▸ mul_ne_zero ha hc)).2
  have ho : ∃ i, x (left i) ≠ 0 := by
    cases a with
    | inl i => exact ⟨i,ha⟩
    | inr i => exact False.elim (mul_ne_zero ha hya (h.pencil_zero i i))
  have hv : squareTest (x ∘ left) := by
    intro i j k l he
    have he' : x (left i) * y (left j) = x (left k) * y (left l) := h.old _ _ _ _ he
    apply mul_right_cancel₀ hya
    simp only [Function.comp_apply, mul_assoc, hs (left j) a, hs (left l) a]
    calc
      _ = x a * (x (left i) * y (left j)) := mul_left_comm _ _ _
      _ = _ := by rw [he',mul_left_comm]
  have hn := hv.first ho
  refine ⟨hn, ?_⟩
  intro he
  have hh := hs (left 0) c
  exact (mul_ne_zero hn hc) (hh.trans (by rw [he,mul_zero]))

theorem squareTest.order (h : squareTest v) (h0 : v 0 = 1) : v 8 ^ 28 = 1 := by
  have nz : v 8 ≠ 0 := h.nonzero (by rw [h0]; exact one_ne_zero) 8
  have h1 : v 1 * v 8 = 1 := by
    have he : v 0 * v 0 = v 1 * v 8 := h.edges 0
    rw [h0,one_mul] at he
    exact he.symm
  have h6 : v 6 = v 8 ^ 2 := by
    have he : v 8 * v 8 = v 0 * v 6 := h.edges 8
    rw [h0, one_mul, ← sq] at he
    exact he.symm
  have h4 : v 4 = v 8 ^ 3 := by
    have he : v 6 * v 6 = v 4 * v 8 := h.edges 6
    apply mul_right_cancel₀ nz
    rw [← he,h6]
    ring
  have h2 : v 2 = v 8 ^ 6 := by
    have he : v 4 * v 4 = v 0 * v 2 := h.edges 4
    rw [h0, one_mul,h4] at he
    rw [← he]
    ring
  have h5 : v 5 = v 8 ^ 12 := by
    have he : v 2 * v 2 = v 0 * v 5 := h.edges 2
    rw [h0, one_mul,h2] at he
    rw [← he]
    ring
  have h7 : v 7 * v 8 ^ 8 = 1 := by
    have he : v 1 * v 1 = v 2 * v 7 := h.edges 1
    rw [h2] at he
    calc
      _ = (v 8 ^ 6 * v 7) * v 8 ^ 2 := by ring
      _ = (v 1 * v 8) ^ 2 := by rw [← he]; ring
      _ = 1 := by rw [h1,one_pow]
  have he : v 7 * v 7 = v 0 * v 5 := h.edges 7
  rw [h0,one_mul,h5] at he
  calc
    _ = v 8 ^ 12 * (v 8 ^ 8)^2 := by ring
    _ = (v 7 * v 8 ^ 8)^2 := by rw [← he]; ring
    _ = 1 := by rw [h7,one_pow]

theorem squareTest.rigid {q : B → ℂ} (h : squareTest v) (g : squareTest q)
    (h0 : v 0 = 1) (g0 : q 0 = 1) (hs : v 8 = q 8) : v = q := by
  have nz := h.nonzero (by rw [h0]; exact one_ne_zero)
  have H (i j k : B) (he : b i + b i = b j + b k) (hi : v i = q i)
      (hk : v k = q k) : v j = q j := by
    apply mul_right_cancel₀ (nz k)
    rw [← h _ _ _ _ he, hi, g _ _ _ _ he,hk]
  have e0 := h0.trans g0.symm
  have e1 := H 0 1 8 (links 0) e0 hs
  have e6 := H 8 6 0 (by decide) hs e0
  have e4 := H 6 4 8 (links 6) e6 hs
  have e2 := H 4 2 0 (by decide) e4 e0
  have e5 := H 2 5 0 (by decide) e2 e0
  have e3 := H 5 3 8 (links 5) e5 hs
  have e7 := H 1 7 2 (by decide) e1 e2
  funext i
  fin_cases i <;> assumption

def point (g : G) : Side → ℂ
  | .inl i => ch (b i - 1) g
  | .inr _ => 0

@[simp] theorem point_left (g : G) (i : B) : point g (left i) = ch (b i - 1) g := rfl
@[simp] theorem point_right (g : G) (i : R) : point g (right i) = 0 := rfl
@[simp] theorem point_lead (g : G) : point g (left 0) = 1 := by
  rw [point_left, show b 0 = 1 by rfl, sub_self, ch_zero]

theorem point_test (g : G) : squareTest (point g ∘ left) := by
  intro i j k l he
  simp only [Function.comp_apply,point_left, ← ch_add, sub_add_sub_comm,he]

theorem classify {x y : Side → ℂ} (h : InW (fun p => x p.1 * y p.2))
    (hx : x (left 0) = 1) (hy : y (left 0) = 1) :
    ∃ g, x = point g ∧ y = point g := by
  have he : y = x := by
    funext i
    have hf : x (left 0) * y i = x i * y (left 0) := h.symm _ _
    rwa [hx,hy,one_mul,mul_one] at hf
  subst y
  have ht : squareTest (x ∘ left) := fun _ _ _ _ ha => h.old _ _ _ _ ha
  obtain ⟨g,hg⟩ := roots_list _ (ht.order hx)
  have he : (x ∘ left) 8 = (point g ∘ left) 8 := by
    rw [← hg]
    exact congrArg (fun a => ch a g) (by decide : (25:G) = b 8 - 1)
  have hh := ht.rigid (point_test g) hx (point_lead g) he
  suffices eq : x = point g from ⟨g,eq,eq⟩
  funext i
  cases i with
  | inl i => exact congrFun hh i
  | inr i =>
    have hv : x (left 0) * x (right i) = 0 := h.mixed _ _
    rwa [hx,one_mul] at hv

end RankOneAddition
