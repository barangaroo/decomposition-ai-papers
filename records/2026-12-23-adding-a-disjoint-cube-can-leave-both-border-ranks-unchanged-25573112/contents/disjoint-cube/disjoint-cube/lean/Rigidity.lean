import Characters
import Mathlib.Tactic.LinearCombination

/-!
# Rigidity of the rank-one locus

Seven equalities of frequencies suffice. First propagate nonvanishing,
then eliminate on the chart, and check the linearization independently.
-/
noncomputable section
namespace DisjointCube

def InW (m : Side × Side → ℂ) := ∃ y, ∀ p, m p = act T y p

def squareTest (v : B → ℂ) :=
  ∀ i j k l, b i + b j = b k + b l → v i * v j = v k * v l

def near : B → B := ![1,3,6,2,0,4,0]
def far : B → B := ![5,4,1,5,2,6,3]

theorem links : ∀ i, b i + b i = b (near i) + b (far i) := by decide

variable {w : Side × Side → ℂ} {v : B → ℂ}

theorem InW.symm (h : InW w) (i j) : w (i,j) = w (j,i) := by
  obtain ⟨y,hy⟩ := h
  rw [hy,hy,block_symm]

theorem InW.old (h : InW w) (i j k l) (he : b i + b j = b k + b l) :
    w (left i,left j) = w (left k,left l) := by
  obtain ⟨y,hy⟩ := h
  rw [hy,hy,oldval,oldval,atB,atB,he]


theorem InW.pencil_zero {x y : Side → ℂ} (h : InW (fun p => x p.1 * y p.2))
    (i j : R) : x (right i) * y (right j) = 0 := by
  obtain ⟨d, hd⟩ := h
  exact (hd (right i,right j)).trans (rrval d i j)

/-- In a mixed block with every left coordinate nonzero, the matching
row support forces the right vector to vanish. -/
theorem InW.kill_mixed {g : B → ℂ} {y : R → ℂ} (h : InW w)
    (hn : ∀ i, g i ≠ 0) (hw : ∀ i j, w (left i, right j) = g i * y j) (j : R) :
    y j = 0 := by
  obtain ⟨d,hd⟩ := h
  have hh (i k) : g i * y k = mix (d ∘ left) i k :=
    (hw _ _).symm.trans ((hd _).trans (lrval d i k))
  have hz : ∀ i : B, ∃ k : B, ∀ l, b l + b k ≠ b i + b 2 := by decide
  have zero (i) : (d ∘ left) i = 0 := by
    obtain ⟨k,hk⟩ := hz i
    have ha : mix (d ∘ left) k (atB i 2) = 0 := by
      apply Finset.sum_eq_zero
      intro l _
      simp [mask,freq_sum,hk l]
    have hy := (mul_eq_zero.mp ((hh _ _).trans ha)).resolve_left (hn k)
    rw [← mix_at (d ∘ left) i 2, ← hh, hy, mul_zero]
  apply (mul_eq_zero.mp _).resolve_left (hn 0)
  rw [hh]
  simp only [mix,zero,zero_mul,Finset.sum_const_zero]

theorem squareTest.edges (h : squareTest v) (i : B) :
    v i * v i = v (near i) * v (far i) := h _ _ _ _ (links i)

theorem squareTest.first (h : squareTest v) (hn : ∃ i, v i ≠ 0) : v 0 ≠ 0 := by
  have one (i k l : B) (he : b i + b i = b k + b l) (hk : v k = 0 ∨ v l = 0) :
      v i = 0 := by
    have hv := (h _ _ _ _ he).trans (mul_eq_zero.mpr hk)
    exact (mul_eq_zero.mp hv).elim id id
  intro e0
  have e4 := one 4 0 2 (links 4) (.inl e0)
  have e6 := one 6 0 3 (links 6) (.inl e0)
  have e5 := one 5 4 6 (links 5) (.inl e4)
  have e1 := one 1 3 4 (links 1) (.inr e4)
  have e2 := one 2 6 1 (links 2) (.inl e6)
  have e3 := one 3 2 5 (links 3) (.inl e2)
  obtain ⟨i,hi⟩ := hn
  apply hi
  fin_cases i <;> assumption

theorem squareTest.nonzero (h : squareTest v) (h0 : v 0 ≠ 0) (i : B) : v i ≠ 0 := by
  have both (i : B) (hi : v i ≠ 0) : v (near i) ≠ 0 ∧ v (far i) ≠ 0 := by
    rw [← mul_ne_zero_iff, ← h.edges]
    exact mul_ne_zero hi hi
  obtain ⟨h1,h5⟩ := both 0 h0
  obtain ⟨h3,h4⟩ := both 1 h1
  have h6 := (both 5 h5).2
  have h2 := (both 3 h3).1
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

theorem squareTest.powers (h : squareTest v) (h0 : v 0 = 1) :
    v 5 ^ 29 = 1 ∧ v 4 = v 5 ^ 6 ∧ v 6 * v 5 ^ 4 = 1 := by
  have nz := h.nonzero (by rw [h0]; exact one_ne_zero)
  have a : v 1 * v 5 = 1 := by
    have := h.edges 0
    rw [h0,one_mul] at this
    exact this.symm
  have c : v 4 * v 6 = v 5 ^ 2 := by
    rw [sq]; exact (h.edges 5).symm
  have e : v 3 * v 4 = v 1 ^ 2 := by
    rw [sq]; exact (h.edges 1).symm
  have f : v 2 = v 4 ^ 2 := by
    have ht : v 4 * v 4 = v 0 * v 2 := h.edges 4
    rw [h0,one_mul,← sq] at ht
    exact ht.symm
  have g : v 3 = v 6 ^ 2 := by
    have ht : v 6 * v 6 = v 0 * v 3 := h.edges 6
    rw [h0,one_mul,← sq] at ht
    exact ht.symm
  have d6 : v 6 * v 5 ^ 4 = 1 := by
    calc
      _ = (v 6 ^ 2 * v 4) * v 5 ^ 2 := by
        rw [show v 5 ^ 4 = (v 5 ^ 2)^2 by ring]
        calc
          _ = v 6 * (v 4 * v 6) * v 5^2 := by rw [c]; ring
          _ = _ := by ring
      _ = 1 := by rw [← g, e, ← mul_pow, a, one_pow]
  have d4 : v 4 = v 5 ^ 6 := by
    calc
      _ = v 4 * (v 6 * v 5 ^ 4) := by rw [d6,mul_one]
      _ = v 5 ^ 6 := by rw [← mul_assoc,c]; ring
  have d3 : v 3 * v 5 ^ 8 = 1 := by rw [g,show v 5 ^ 8 = (v 5 ^ 4)^2 by ring,
                                          ← mul_pow,d6,one_pow]
  have ee : v 3 * v 3 = v 2 * v 5 := h.edges 3
  refine ⟨?_,d4,d6⟩
  calc
    _ = ((v 5^6)^2 * v 5) * (v 5^8)^2 := by ring
    _ = 1 := by rw [← d4,← f,← ee,← sq,← mul_pow,d3,one_pow]

theorem squareTest.rigid {q : B → ℂ} (h : squareTest v) (g : squareTest q)
    (h0 : v 0 = 1) (g0 : q 0 = 1) (hs : v 5 = q 5) : v = q := by
  have nz := h.nonzero (by rw [h0]; exact one_ne_zero)
  have H (i j k : B) (he : b i + b i = b j + b k) (hi : v i = q i)
      (hk : v k = q k) : v j = q j := by
    apply mul_right_cancel₀ (nz k)
    rw [← h _ _ _ _ he, hi, g _ _ _ _ he,hk]
  have e0 := h0.trans g0.symm
  have e1 := H 0 1 5 (links 0) e0 hs
  have e4 := (h.powers h0).2.1.trans ((congrArg (fun x : ℂ => x^6) hs).trans
                                    (g.powers g0).2.1.symm)
  have e6 := H 5 6 4 (by decide) hs e4
  have e3 := H 6 3 0 (by decide) e6 e0
  have e2 := H 4 2 0 (by decide) e4 e0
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
  obtain ⟨g,hg⟩ := roots_list _ (ht.powers hx).1
  have he : (x ∘ left) 5 = (point g ∘ left) 5 := by
    rw [← hg]
    exact congrArg (fun a => ch a g) (by decide : (23:G) = b 5 - 1)
  have hh := ht.rigid (point_test g) hx (point_lead g) he
  suffices eq : x = point g from ⟨g,eq,eq⟩
  funext i
  cases i with
  | inl i => exact congrFun hh i
  | inr i =>
    exact h.kill_mixed (g := x ∘ left) (y := x ∘ right)
      (ht.nonzero (by rw [Function.comp_apply,hx];exact one_ne_zero)) (fun _ _ => rfl) i

end DisjointCube
