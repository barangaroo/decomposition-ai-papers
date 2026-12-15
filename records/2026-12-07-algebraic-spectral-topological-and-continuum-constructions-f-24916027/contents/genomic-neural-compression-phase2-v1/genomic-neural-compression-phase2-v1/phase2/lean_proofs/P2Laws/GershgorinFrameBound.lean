import P2Laws.CayleyDiracConservation

/-!
# Rational Gershgorin Riesz-Frame Sandwich & Meyer-Set Full-Rank Law (Stream 4 RT-3 + Phase 1 Regime II)

Zero-Mathlib Core-Lean 4.36.0 formalization over `Rat`:
For ALL `H >= 1`, ANY symmetric matrix `G : Fin H -> Fin H -> Rat` (`G j i = G i j`), and ANY
`delta : Rat` satisfying the Gershgorin diagonal-dominance bound:
  `forall i, |G i i - 1| + sum_{j != i} |G i j| <= delta`:
1. **Exact Quadratic-Form Riesz-Frame Sandwich (`gershgorin_quad_sandwich`):**
   For EVERY vector `v : Fin H -> Rat`,
     `(1 - delta) * ||v||_2^2 <= v^T G v <= (1 + delta) * ||v||_2^2`.
2. **Gram-Matrix / Meyer-Set Dictionary Corollary (`gershgorin_gram_frame_sandwich`):**
   For ANY `N x H` dictionary matrix `U` whose Gram matrix `G = U^T U` obeys the Gershgorin
   bound `<= delta`, EVERY coefficient vector `v : Fin H -> Rat` satisfies
     `(1 - delta) * ||v||_2^2 <= ||U v||_2^2 <= (1 + delta) * ||v||_2^2`.
3. **Strict Full-Rank / Invertibility Corollary (`gershgorin_full_rank`):**
   If `delta < 1` and `G v = 0`, then `v = 0` identically!
-/

namespace P2Laws

private theorem rat_add4_g (a b c d : Rat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Rat.add_assoc, ← Rat.add_assoc b c d, Rat.add_comm b c, Rat.add_assoc c b d, ← Rat.add_assoc]

private theorem rat_two_eq_g : (2 : Rat) = 1 + 1 := by
  rw [show (1 : Rat) = ((1 : Int) : Rat) from rfl,
      show (2 : Rat) = ((2 : Int) : Rat) from rfl, ← Rat.intCast_add]
  rfl

private theorem rat_neg_nonneg_of_not_nonneg {x : Rat} (h : ¬ (0 ≤ x)) : 0 ≤ -x := by
  have hlt : x < 0 := Rat.not_le.mp h
  have h1 := (Rat.add_lt_add_right (c := -x)).2 hlt
  rw [Rat.add_neg_cancel, Rat.zero_add] at h1
  exact Rat.le_of_lt h1

/-- Exact rational absolute value. -/
def absQ (x : Rat) : Rat := if 0 ≤ x then x else -x

theorem absQ_nonneg (x : Rat) : 0 ≤ absQ x := by
  unfold absQ
  by_cases h : 0 ≤ x
  · simp [h]
  · simp only [h, ↓reduceIte]
    exact rat_neg_nonneg_of_not_nonneg h

theorem le_absQ (x : Rat) : x ≤ absQ x := by
  unfold absQ
  by_cases h : 0 ≤ x
  · simp only [h, ↓reduceIte]; exact Rat.le_refl
  · simp only [h, ↓reduceIte]
    exact Rat.le_trans (Rat.le_of_lt (Rat.not_le.mp h)) (rat_neg_nonneg_of_not_nonneg h)

theorem neg_le_absQ (x : Rat) : -x ≤ absQ x := by
  unfold absQ
  by_cases h : 0 ≤ x
  · simp only [h, ↓reduceIte]
    have hneg : -x ≤ 0 := by
      have h1 := (Rat.add_le_add_right (c := -x)).2 h
      rw [Rat.zero_add, Rat.add_neg_cancel] at h1
      exact h1
    exact Rat.le_trans hneg h
  · simp only [h, ↓reduceIte]; exact Rat.le_refl

theorem neg_absQ_le (x : Rat) : -absQ x ≤ x := by
  have h := neg_le_absQ x
  have h1 := (Rat.add_le_add_right (c := x - absQ x)).2 h
  rw [Rat.sub_eq_add_neg, ← Rat.add_assoc, Rat.add_comm (-x) x, Rat.add_neg_cancel, Rat.zero_add,
      Rat.add_comm x (-absQ x), ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add] at h1
  exact h1

theorem absQ_mul (x y : Rat) : absQ (x * y) = absQ x * absQ y := by
  unfold absQ
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · have hxy : 0 ≤ x * y := Rat.mul_nonneg hx hy
    simp [hx, hy, hxy]
  · have hny : 0 ≤ -y := rat_neg_nonneg_of_not_nonneg hy
    have hnxy : 0 ≤ -(x * y) := by
      rw [← Rat.mul_neg]; exact Rat.mul_nonneg hx hny
    by_cases hxy : 0 ≤ x * y
    · have h0 : x * y = 0 := Rat.le_antisymm (by
        have h1 := (Rat.add_le_add_right (c := x * y)).2 hnxy
        rw [Rat.zero_add, Rat.add_comm (-(x * y)), Rat.add_neg_cancel] at h1; exact h1) hxy
      simp only [hx, hy, ↓reduceIte, Rat.mul_neg, h0]; rfl
    · simp only [hx, hy, hxy, ↓reduceIte, Rat.mul_neg]
  · have hnx : 0 ≤ -x := rat_neg_nonneg_of_not_nonneg hx
    have hnxy : 0 ≤ -(x * y) := by
      rw [← Rat.neg_mul]; exact Rat.mul_nonneg hnx hy
    by_cases hxy : 0 ≤ x * y
    · have h0 : x * y = 0 := Rat.le_antisymm (by
        have h1 := (Rat.add_le_add_right (c := x * y)).2 hnxy
        rw [Rat.zero_add, Rat.add_comm (-(x * y)), Rat.add_neg_cancel] at h1; exact h1) hxy
      simp only [hx, hy, ↓reduceIte, Rat.neg_mul, h0]; rfl
    · simp only [hx, hy, hxy, ↓reduceIte, Rat.neg_mul]
  · have hnx : 0 ≤ -x := rat_neg_nonneg_of_not_nonneg hx
    have hny : 0 ≤ -y := rat_neg_nonneg_of_not_nonneg hy
    have hxy : 0 ≤ x * y := by
      have h := Rat.mul_nonneg hnx hny
      rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at h
      exact h
    simp only [hx, hy, hxy, ↓reduceIte, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]

private theorem rat_sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have hn : 0 ≤ -x := rat_neg_nonneg_of_not_nonneg h
    have h2 := Rat.mul_nonneg hn hn
    rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at h2
    exact h2

/-- Rational AM-GM: `2 * |a * b| <= a^2 + b^2` (since `(|a| - |b|)^2 >= 0`). -/
theorem rat_two_abs_mul_le_sq (a b : Rat) :
    2 * absQ (a * b) ≤ a * a + b * b := by
  have hsq_eq : ∀ x : Rat, absQ x * absQ x = x * x := by
    intro x; unfold absQ; by_cases h : 0 ≤ x <;> simp [h, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
  have hdiff_sq : 0 ≤ (absQ a - absQ b) * (absQ a - absQ b) := rat_sq_nonneg (absQ a - absQ b)
  have hexpand : (absQ a - absQ b) * (absQ a - absQ b) = (a * a + b * b) - 2 * absQ (a * b) := by
    rw [absQ_mul, Rat.sub_eq_add_neg, Rat.add_mul, Rat.mul_add, Rat.mul_add,
        Rat.mul_neg, Rat.neg_mul, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, hsq_eq a, hsq_eq b,
        Rat.mul_comm (absQ b) (absQ a)]
    rw [Rat.sub_eq_add_neg, rat_two_eq_g, Rat.add_mul, Rat.one_mul, Rat.neg_add]
    rw [Rat.add_comm (-(absQ a * absQ b)) (b * b)]
    exact rat_add4_g (a * a) (-(absQ a * absQ b)) (b * b) (-(absQ a * absQ b))
  rw [hexpand] at hdiff_sq
  have h1 := (Rat.add_le_add_right (c := 2 * absQ (a * b))).2 hdiff_sq
  rw [Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_comm (-(2 * absQ (a * b))),
      Rat.add_neg_cancel, Rat.add_zero] at h1
  exact h1

/-- Quadratic form `v^T G v = sum_{i, j} v_i G_{ij} v_j`. -/
def quadFormQ {H : Nat} (G : Fin H → Fin H → Rat) (v : Fin H → Rat) : Rat :=
  sumFinQ H (fun i => sumFinQ H (fun j => v i * (G i j * v j)))

/-- Gershgorin row radius `|G_{ii} - 1| + sum_{j != i} |G_{ij}|`. -/
def gershgorinRadius {H : Nat} (G : Fin H → Fin H → Rat) (i : Fin H) : Rat :=
  sumFinQ H (fun j => if i = j then absQ (G i i - 1) else absQ (G i j))

private theorem sumFinQ_le_q {H : Nat} {f g : Fin H → Rat} (h : ∀ i : Fin H, f i ≤ g i) :
    sumFinQ H f ≤ sumFinQ H g := by
  unfold sumFinQ
  have hnat : ∀ (r : Nat) (a b : Nat → Rat), (∀ k, k < r → a k ≤ b k) → sumNatQ r a ≤ sumNatQ r b := by
    intro r a b hab
    induction r with
    | zero => exact Rat.le_refl
    | succ q ih =>
      simp only [sumNatQ]
      have h1 : sumNatQ q a + a q ≤ sumNatQ q b + a q :=
        (Rat.add_le_add_right (c := a q)).2 (ih (fun k hk => hab k (Nat.lt_succ_of_lt hk)))
      have h2 : sumNatQ q b + a q ≤ sumNatQ q b + b q :=
        (Rat.add_le_add_left (c := sumNatQ q b)).2 (hab q (Nat.lt_succ_self q))
      exact Rat.le_trans h1 h2
  apply hnat
  intro k hk
  simp only [hk, ↓reduceDIte]
  exact h ⟨k, hk⟩

private theorem sumFinQ_single_pick {H : Nat} (i : Fin H) (f : Fin H → Rat) :
    sumFinQ H (fun k => if k = i then f k else 0) = f i := by
  have haux : ∀ (r : Nat) (g : Nat → Rat),
      i.val < r → (∀ k, k < r → k ≠ i.val → g k = 0) → sumNatQ r g = g i.val := by
    intro r g hi hzero
    induction r with
    | zero => omega
    | succ q ih =>
      simp only [sumNatQ]
      by_cases hqi : q = i.val
      · have h0 : sumNatQ q g = 0 := by
          have hz : ∀ t, t ≤ q → (∀ k, k < t → g k = 0) → sumNatQ t g = 0 := by
            intro t _ hzt
            induction t with
            | zero => rfl
            | succ s ihs =>
              simp only [sumNatQ, hzt s (Nat.lt_succ_self s), Rat.add_zero]
              exact ihs (by omega) (fun k hk => hzt k (Nat.lt_succ_of_lt hk))
          exact hz q (Nat.le_refl q) (fun k hk => hzero k (Nat.lt_succ_of_lt hk) (by omega))
        rw [h0, Rat.zero_add, hqi]
      · rw [hzero q (Nat.lt_succ_self q) hqi, Rat.add_zero]
        exact ih (by omega) (fun k hk hne => hzero k (Nat.lt_succ_of_lt hk) hne)
  unfold sumFinQ
  have hr := haux H (fun k => if h : k < H then (if ⟨k, h⟩ = i then f ⟨k, h⟩ else 0) else 0) i.isLt (by
    intro k hk hne
    simp only [hk, ↓reduceDIte]
    have hfin : (⟨k, hk⟩ : Fin H) ≠ i := fun heq => hne (congrArg Fin.val heq)
    simp [hfin])
  rw [hr]
  simp [i.isLt]

/-- Core Gershgorin Perturbation Bound (`|v^T G v - ||v||_2^2| <= delta * ||v||_2^2`):
    Proved directly over `Rat` via AM-GM `2|v_i v_j| <= v_i^2 + v_j^2` and symmetry `G_{ji} = G_{ij}`! -/
theorem gershgorin_deviation_bound {H : Nat} (G : Fin H → Fin H → Rat)
    (hSym : ∀ i j : Fin H, G j i = G i j)
    (delta : Rat)
    (hDom : ∀ i : Fin H, gershgorinRadius G i ≤ delta)
    (v : Fin H → Rat) :
    -(delta * normSqQ v) ≤ quadFormQ G v - normSqQ v ∧ quadFormQ G v - normSqQ v ≤ delta * normSqQ v := by
  let E : Fin H → Fin H → Rat := fun i j => if i = j then G i i - 1 else G i j
  have hE_sym : ∀ i j : Fin H, E j i = E i j := by
    intro i j
    by_cases h : i = j
    · subst h; rfl
    · have hji : j ≠ i := Ne.symm h
      simp [E, h, hji, hSym i j]
  have hDiffEq : quadFormQ G v - normSqQ v
               = sumFinQ H (fun i => sumFinQ H (fun j => E i j * (v i * v j))) := by
    have hAdd : sumFinQ H (fun i => sumFinQ H (fun j => E i j * (v i * v j))) + normSqQ v
              = quadFormQ G v := by
      unfold quadFormQ normSqQ dotQ
      rw [← sumFinQ_add]
      apply sumFinQ_congr
      intro i
      have hOne : v i * v i = sumFinQ H (fun j => if j = i then v i * v j else 0) :=
        (sumFinQ_single_pick i (fun j => v i * v j)).symm
      rw [hOne, ← sumFinQ_add]
      apply sumFinQ_congr
      intro j
      by_cases hji : j = i
      · subst hji
        simp only [E, ↓reduceIte, Rat.sub_eq_add_neg, Rat.add_mul, Rat.one_mul, Rat.neg_mul,
                   Rat.add_assoc, Rat.add_comm (-(v j * v j)), Rat.add_neg_cancel, Rat.add_zero]
        rw [← Rat.mul_assoc, Rat.mul_comm (G j j) (v j), Rat.mul_assoc, Rat.mul_comm (v j) (G j j)]
      · have hij : i ≠ j := Ne.symm hji
        simp only [E, hij, hji, ↓reduceIte, Rat.add_zero]
        rw [← Rat.mul_assoc, Rat.mul_comm (G i j) (v i), Rat.mul_assoc]
    have hsub := congrArg (· + -normSqQ v) hAdd
    rw [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg] at hsub
    exact hsub.symm
  have hMain : sumFinQ H (fun i => sumFinQ H (fun j => absQ (E i j) * absQ (v i * v j)))
             ≤ delta * normSqQ v := by
    have h2 : (2 : Rat) * sumFinQ H (fun i => sumFinQ H (fun j => absQ (E i j) * absQ (v i * v j)))
            ≤ (2 : Rat) * (delta * normSqQ v) := by
      have hStep1 :
          (2 : Rat) * sumFinQ H (fun i => sumFinQ H (fun j => absQ (E i j) * absQ (v i * v j)))
          ≤ sumFinQ H (fun i => sumFinQ H (fun j => absQ (E i j) * (v i * v i) + absQ (E i j) * (v j * v j))) := by
        rw [← sumFinQ_mul_left]
        apply sumFinQ_le_q; intro i
        rw [← sumFinQ_mul_left]
        apply sumFinQ_le_q; intro j
        have hamgm := rat_two_abs_mul_le_sq (v i) (v j)
        have hm := Rat.mul_le_mul_of_nonneg_left hamgm (absQ_nonneg (E i j))
        rw [Rat.mul_add] at hm
        rw [← Rat.mul_assoc, Rat.mul_comm 2 (absQ (E i j)), Rat.mul_assoc]
        exact hm
      have hStep2 :
          sumFinQ H (fun i => sumFinQ H (fun j => absQ (E i j) * (v i * v i) + absQ (E i j) * (v j * v j)))
          = (2 : Rat) * sumFinQ H (fun i => gershgorinRadius G i * (v i * v i)) := by
        have hSplit :
            sumFinQ H (fun i => sumFinQ H (fun j => absQ (E i j) * (v i * v i) + absQ (E i j) * (v j * v j)))
            = sumFinQ H (fun i => sumFinQ H (fun j => absQ (E i j) * (v i * v i)))
              + sumFinQ H (fun i => sumFinQ H (fun j => absQ (E i j) * (v j * v j))) := by
          rw [← sumFinQ_add]
          apply sumFinQ_congr; intro i; exact sumFinQ_add _ _
        have hSwapTerm :
            sumFinQ H (fun i => sumFinQ H (fun j => absQ (E i j) * (v j * v j)))
            = sumFinQ H (fun i => sumFinQ H (fun j => absQ (E i j) * (v i * v i))) := by
          rw [sumFinQ_swap]
          apply sumFinQ_congr; intro j
          apply sumFinQ_congr; intro i
          rw [hE_sym i j]
        have hFact :
            sumFinQ H (fun i => sumFinQ H (fun j => absQ (E i j) * (v i * v i)))
            = sumFinQ H (fun i => gershgorinRadius G i * (v i * v i)) := by
          apply sumFinQ_congr; intro i
          have hcomm : sumFinQ H (fun j => absQ (E i j) * (v i * v i))
                     = sumFinQ H (fun j => (v i * v i) * absQ (E i j)) := by
            apply sumFinQ_congr; intro j; exact Rat.mul_comm _ _
          rw [hcomm, sumFinQ_mul_left, Rat.mul_comm]
          congr 1
          unfold gershgorinRadius E
          apply sumFinQ_congr; intro j
          by_cases h : i = j <;> simp [h]
        rw [hSplit, hSwapTerm, hFact, rat_two_eq_g, Rat.add_mul, Rat.one_mul]
      have hStep3 :
          (2 : Rat) * sumFinQ H (fun i => gershgorinRadius G i * (v i * v i))
          ≤ (2 : Rat) * (delta * normSqQ v) := by
        apply Rat.mul_le_mul_of_nonneg_left _ (by decide : (0 : Rat) ≤ 2)
        unfold normSqQ dotQ
        rw [← sumFinQ_mul_left]
        apply sumFinQ_le_q; intro i
        exact Rat.mul_le_mul_of_nonneg_right (hDom i) (rat_sq_nonneg (v i))
      exact Rat.le_trans hStep1 (by rw [hStep2]; exact hStep3)
    have h2pos : (0 : Rat) < 2 := by decide
    have h2ne : (2 : Rat) ≠ 0 := by decide
    have hinv := Rat.mul_le_mul_of_nonneg_left h2 (Rat.le_of_lt (Rat.inv_pos.2 h2pos))
    rw [← Rat.mul_assoc, ← Rat.mul_assoc, Rat.inv_mul_cancel _ h2ne, Rat.one_mul, Rat.one_mul] at hinv
    exact hinv
  rw [hDiffEq]
  constructor
  · have hLo :
        -sumFinQ H (fun i => sumFinQ H (fun j => absQ (E i j) * absQ (v i * v j)))
        ≤ sumFinQ H (fun i => sumFinQ H (fun j => E i j * (v i * v j))) := by
      rw [← sumFinQ_neg]
      apply sumFinQ_le_q; intro i
      rw [← sumFinQ_neg]
      apply sumFinQ_le_q; intro j
      rw [← absQ_mul]
      exact neg_absQ_le _
    let S := sumFinQ H (fun i => sumFinQ H (fun j => absQ (E i j) * absQ (v i * v j)))
    let B := delta * normSqQ v
    have hNegMain : -B ≤ -S := by
      have h1 := (Rat.add_le_add_right (c := -B + -S)).2 (hMain : S ≤ B)
      have hL : S + (-B + -S) = -B := by
        rw [Rat.add_comm (-B) (-S), ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
      have hR : B + (-B + -S) = -S := by
        rw [← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
      rw [hL, hR] at h1
      exact h1
    exact Rat.le_trans hNegMain hLo
  · have hHi :
        sumFinQ H (fun i => sumFinQ H (fun j => E i j * (v i * v j)))
        ≤ sumFinQ H (fun i => sumFinQ H (fun j => absQ (E i j) * absQ (v i * v j))) := by
      apply sumFinQ_le_q; intro i
      apply sumFinQ_le_q; intro j
      rw [← absQ_mul]
      exact le_absQ _
    exact Rat.le_trans hHi hMain

/-- Theorem RT-3 Core (Rational Gershgorin Riesz-Frame Sandwich):
    `(1 - delta) * ||v||_2^2 <= v^T G v <= (1 + delta) * ||v||_2^2` for ALL `v in Rat^H`! -/
theorem gershgorin_quad_sandwich {H : Nat} (G : Fin H → Fin H → Rat)
    (hSym : ∀ i j : Fin H, G j i = G i j)
    (delta : Rat)
    (hDom : ∀ i : Fin H, gershgorinRadius G i ≤ delta)
    (v : Fin H → Rat) :
    (1 - delta) * normSqQ v ≤ quadFormQ G v ∧ quadFormQ G v ≤ (1 + delta) * normSqQ v := by
  rcases gershgorin_deviation_bound G hSym delta hDom v with ⟨hLo, hHi⟩
  constructor
  · have h1 := (Rat.add_le_add_right (c := normSqQ v)).2 hLo
    rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_comm (-normSqQ v), Rat.add_neg_cancel,
        Rat.add_zero] at h1
    have hL : (1 - delta) * normSqQ v = -(delta * normSqQ v) + normSqQ v := by
      rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.one_mul, Rat.neg_mul, Rat.add_comm]
    rw [hL]
    exact h1
  · have h1 := (Rat.add_le_add_right (c := normSqQ v)).2 hHi
    rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_comm (-normSqQ v), Rat.add_neg_cancel,
        Rat.add_zero] at h1
    have hR : (1 + delta) * normSqQ v = delta * normSqQ v + normSqQ v := by
      rw [Rat.add_mul, Rat.one_mul, Rat.add_comm]
    rw [hR]
    exact h1

/-- Dictionary / Meyer-Set Gram Corollary:
    For ANY `N x H` matrix `U` whose Gram matrix `G = U^T U` obeys Gershgorin dominance `<= delta`,
    `(1 - delta) * ||v||_2^2 <= ||U v||_2^2 <= (1 + delta) * ||v||_2^2` for ALL `v in Rat^H`! -/
def colGramQ {N H : Nat} (U : Fin N → Fin H → Rat) (i j : Fin H) : Rat :=
  sumFinQ N (fun r => U r i * U r j)

theorem gershgorin_gram_frame_sandwich {N H : Nat} (U : Fin N → Fin H → Rat)
    (delta : Rat)
    (hDom : ∀ i : Fin H, gershgorinRadius (colGramQ U) i ≤ delta)
    (v : Fin H → Rat) :
    (1 - delta) * normSqQ v ≤ normSqQ (matVecQ U v)
    ∧ normSqQ (matVecQ U v) ≤ (1 + delta) * normSqQ v := by
  have hSym : ∀ i j : Fin H, colGramQ U j i = colGramQ U i j := by
    intro i j; unfold colGramQ; apply sumFinQ_congr; intro r; exact Rat.mul_comm _ _
  have hQuadEq : quadFormQ (colGramQ U) v = normSqQ (matVecQ U v) := by
    unfold quadFormQ colGramQ normSqQ dotQ matVecQ
    have hL :
        sumFinQ H (fun i => sumFinQ H (fun j => v i * (sumFinQ N (fun r => U r i * U r j) * v j)))
        = sumFinQ H (fun i => sumFinQ H (fun j => sumFinQ N (fun r => (U r i * v i) * (U r j * v j)))) := by
      apply sumFinQ_congr; intro i
      apply sumFinQ_congr; intro j
      have hcomm : sumFinQ N (fun r => U r i * U r j) * v j
                 = sumFinQ N (fun r => (U r i * U r j) * v j) := by
        rw [Rat.mul_comm, ← sumFinQ_mul_left]
        apply sumFinQ_congr; intro r; exact Rat.mul_comm _ _
      rw [hcomm, ← sumFinQ_mul_left]
      apply sumFinQ_congr; intro r
      rw [← Rat.mul_assoc, Rat.mul_comm (v i) (U r i * U r j), Rat.mul_assoc (U r i) (U r j),
          Rat.mul_comm (U r j) (v i), ← Rat.mul_assoc (U r i) (v i), Rat.mul_assoc (U r i * v i)]
    have hR :
        sumFinQ N (fun r => sumFinQ H (fun i => U r i * v i) * sumFinQ H (fun j => U r j * v j))
        = sumFinQ N (fun r => sumFinQ H (fun i => sumFinQ H (fun j => (U r i * v i) * (U r j * v j)))) := by
      apply sumFinQ_congr; intro r
      have h1 : sumFinQ H (fun i => U r i * v i) * sumFinQ H (fun j => U r j * v j)
              = sumFinQ H (fun i => (U r i * v i) * sumFinQ H (fun j => U r j * v j)) := by
        rw [Rat.mul_comm, ← sumFinQ_mul_left]
        apply sumFinQ_congr; intro i; exact Rat.mul_comm _ _
      rw [h1]
      apply sumFinQ_congr; intro i
      rw [← sumFinQ_mul_left]
    rw [hL, hR]
    -- Swap `(i, j, r)` -> `(i, r, j)` -> `(r, i, j)`!
    calc
      sumFinQ H (fun i => sumFinQ H (fun j => sumFinQ N (fun r => (U r i * v i) * (U r j * v j))))
          = sumFinQ H (fun i => sumFinQ N (fun r => sumFinQ H (fun j => (U r i * v i) * (U r j * v j)))) := by
            apply sumFinQ_congr; intro i; exact sumFinQ_swap _
      _ = sumFinQ N (fun r => sumFinQ H (fun i => sumFinQ H (fun j => (U r i * v i) * (U r j * v j)))) :=
            sumFinQ_swap _
  rw [← hQuadEq]
  exact gershgorin_quad_sandwich (colGramQ U) hSym delta hDom v

/-- Full-Rank / Invertibility Corollary:
    If `delta < 1` and `G` is symmetric with Gershgorin radius `<= delta`, then `G v = 0 -> v = 0`! -/
theorem gershgorin_full_rank {H : Nat} (G : Fin H → Fin H → Rat)
    (hSym : ∀ i j : Fin H, G j i = G i j)
    (delta : Rat) (hLt : delta < 1)
    (hDom : ∀ i : Fin H, gershgorinRadius G i ≤ delta)
    (v : Fin H → Rat) (hZero : ∀ i : Fin H, matVecQ G v i = 0) :
    ∀ i : Fin H, v i = 0 := by
  have hQ0 : quadFormQ G v = 0 := by
    have h1 : quadFormQ G v = dotQ v (matVecQ G v) := by
      unfold quadFormQ dotQ matVecQ
      apply sumFinQ_congr; intro i; rw [← sumFinQ_mul_left]
    rw [h1]
    unfold dotQ
    rw [sumFinQ_congr (fun i => by rw [hZero i, Rat.mul_zero]), sumFinQ_zero]
  have hLo := (gershgorin_quad_sandwich G hSym delta hDom v).1
  rw [hQ0] at hLo
  have h1md_pos : 0 < 1 - delta := by
    have h1 := (Rat.add_lt_add_right (c := -delta)).2 hLt
    rw [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h1
    exact h1
  have hNormLe0 : normSqQ v ≤ 0 := by
    have hne : 1 - delta ≠ 0 := by intro heq; rw [heq] at h1md_pos; exact (by decide : ¬((0 : Rat) < 0)) h1md_pos
    have hmul := Rat.mul_le_mul_of_nonneg_left hLo (Rat.le_of_lt (Rat.inv_pos.2 h1md_pos))
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hne, Rat.one_mul, Rat.mul_zero] at hmul
    exact hmul
  intro i
  have hViSqLe : v i * v i ≤ normSqQ v := by
    have hOne : v i * v i = sumFinQ H (fun k => if k = i then v k * v k else 0) :=
      (sumFinQ_single_pick i (fun k => v k * v k)).symm
    rw [hOne]
    unfold normSqQ dotQ
    apply sumFinQ_le_q; intro k
    by_cases hki : k = i
    · simp only [hki, ↓reduceIte]; exact Rat.le_refl
    · simp only [hki, ↓reduceIte]; exact rat_sq_nonneg (v k)
  have hSq0 : v i * v i = 0 := Rat.le_antisymm (Rat.le_trans hViSqLe hNormLe0) (rat_sq_nonneg (v i))
  by_cases hv0 : v i = 0
  · exact hv0
  · exfalso
    have hinv := congrArg ((v i)⁻¹ * ·) hSq0
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hv0, Rat.one_mul, Rat.mul_zero] at hinv
    exact hv0 hinv

end P2Laws
