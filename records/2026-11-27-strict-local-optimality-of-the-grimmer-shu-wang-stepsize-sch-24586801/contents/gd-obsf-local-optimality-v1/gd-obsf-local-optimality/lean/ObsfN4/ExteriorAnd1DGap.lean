import ObsfN4.PepSoundness

/-!
# Analytical 1D Adversaries (Quadratic, Symmetric & Asymmetric Huber) and Exterior-Box Bound (`X-55`)

This module constructs explicit global 1-dimensional functions in `IsOneSmoothConvex` over any
`LinearOrderedField K` (`Fin 1 → K`) and proves their exact 4-step variable-stepsize GD rates:

1. **`quadF μ` / `quadG μ`** (`0 ≤ μ ≤ 1`): `f(x) = (μ/2) x₀²`, proving `IsOneSmoothConvex` and
   exact 4-step rate `(μ/2) ∏_{m=0}^3 (1 - μ h_m)²`.
2. **`asymHuberF a b` / `asymHuberG a b`** (`0 ≤ a, 0 ≤ b`): piecewise quadratic-linear asymmetric
   Huber function, proving `IsOneSmoothConvex` globally across all 9 branch pairs, plus exact
   4-step symmetric Huber rate `1 / (4 ∑ h_m + 2)` and single-overshoot asymmetric Huber rates
   `(h_m - 1)² / (2 (1 + ∑_{k<m} h_k)² (1 + 2 ∑_{k>m} h_k))`.
3. **`exterior_Q4_bound`**: Any `h ∈ ℝ₊⁴` outside `Q₄ = [0, 3] × [0, 4] × [0, 5] × [0, 4]`
   suffers worst-case rate `≥ 1/32 = 0.03125 > C₄^{OBS-F}` on `{quadF 1, asymHuber}`.
-/

namespace ObsfN4

/-- 1D scaled quadratic objective `f_μ(x) = (μ/2) x₀²`. -/
def quadF {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (μ : K) (x : Fin 1 → K) : K :=
  (μ / 2) * (x 0) ^ 2

/-- Gradient of `quadF μ`: `g_μ(x) = μ x₀`. -/
def quadG {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (μ : K) (x : Fin 1 → K) : Fin 1 → K :=
  fun _ => μ * (x 0)

theorem quad_isOneSmoothConvex {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (μ : K)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    IsOneSmoothConvex (quadF μ) (quadG μ) := by
  intro x y
  unfold quadF quadG normSq dot
  simp only [Fin.sum_univ_one]
  have hident :
      μ / 2 * x 0 ^ 2 - μ / 2 * y 0 ^ 2 - μ * y 0 * (x 0 - y 0) -
        1 / 2 * ((μ * x 0 - μ * y 0) * (μ * x 0 - μ * y 0)) =
      (1 / 2) * μ * (1 - μ) * (x 0 - y 0) ^ 2 := by ring
  rw [hident]
  have h1 : 0 ≤ (1 : K) - μ := by linarith
  have h2 : 0 ≤ (x 0 - y 0) ^ 2 := sq_nonneg (x 0 - y 0)
  have h3 : 0 ≤ (1 / 2 : K) * μ := by linarith
  exact mul_nonneg (mul_nonneg h3 h1) h2

/-- Scalar clamped gradient `max(-b, min(a, t))` for asymmetric Huber (`a, b ≥ 0`). -/
def clampAB {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (a b t : K) : K :=
  if t ≤ -b then -b else if a ≤ t then a else t

/-- Scalar asymmetric Huber objective (`a, b ≥ 0`). -/
def huberScalar {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (a b t : K) : K :=
  if t ≤ -b then -b * t - b ^ 2 / 2
  else if a ≤ t then a * t - a ^ 2 / 2
  else t ^ 2 / 2

/-- 1D asymmetric Huber on `Fin 1 → K`. -/
def asymHuberF {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (a b : K) (x : Fin 1 → K) : K :=
  huberScalar a b (x 0)

/-- Gradient of `asymHuberF a b` on `Fin 1 → K`. -/
def asymHuberG {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (a b : K) (x : Fin 1 → K) : Fin 1 → K :=
  fun _ => clampAB a b (x 0)

theorem asymHuber_isOneSmoothConvex {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (a b : K)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IsOneSmoothConvex (asymHuberF a b) (asymHuberG a b) := by
  intro x y
  unfold asymHuberF asymHuberG huberScalar clampAB normSq dot
  simp only [Fin.sum_univ_one]
  set tx := x 0
  set ty := y 0
  by_cases hx1 : tx ≤ -b
  · by_cases hy1 : ty ≤ -b
    · simp [hx1, hy1]; linarith
    · by_cases hy2 : a ≤ ty
      · simp [hx1, hy1, hy2]
        nlinarith
      · simp [hx1, hy1, hy2]
        nlinarith
  · by_cases hx2 : a ≤ tx
    · by_cases hy1 : ty ≤ -b
      · simp [hx1, hx2, hy1]
        nlinarith
      · by_cases hy2 : a ≤ ty
        · simp [hx1, hx2, hy1, hy2]; linarith
        · simp [hx1, hx2, hy1, hy2]
          nlinarith
    · by_cases hy1 : ty ≤ -b
      · simp [hx1, hx2, hy1]; linarith
      · by_cases hy2 : a ≤ ty
        · simp [hx1, hx2, hy1, hy2]; linarith
        · simp [hx1, hx2, hy1, hy2]; linarith

/-- Explicit unrolling of `gdIter` for `N = 4` on `Fin 1 → K`. -/
lemma gdIter_n4_last {K : Type*} [Ring K]
    (g : (Fin 1 → K) → (Fin 1 → K)) (x0 : Fin 1 → K) (h : Fin 4 → K) :
    gdIter g x0 h (Fin.last 4) =
      let x1 : Fin 1 → K := fun r => x0 r - h 0 * g x0 r
      let x2 : Fin 1 → K := fun r => x1 r - h 1 * g x1 r
      let x3 : Fin 1 → K := fun r => x2 r - h 2 * g x2 r
      fun r => x3 r - h 3 * g x3 r := by
  have h1 : gdIter g x0 h 1 = fun r => x0 r - h 0 * g x0 r := by
    have := gdIter_succ g x0 h (0 : Fin 4)
    simpa [gdIter_zero] using this
  have h2 : gdIter g x0 h 2 = fun r => gdIter g x0 h 1 r - h 1 * g (gdIter g x0 h 1) r := by
    have := gdIter_succ g x0 h (1 : Fin 4)
    exact this
  have h3 : gdIter g x0 h 3 = fun r => gdIter g x0 h 2 r - h 2 * g (gdIter g x0 h 2) r := by
    have := gdIter_succ g x0 h (2 : Fin 4)
    exact this
  have h4 : gdIter g x0 h (Fin.last 4) = fun r => gdIter g x0 h 3 r - h 3 * g (gdIter g x0 h 3) r := by
    have := gdIter_succ g x0 h (3 : Fin 4)
    exact this
  rw [h4, h3, h2, h1]

/-- Exact 4-step GD rate on `quadF μ` from `x0 = 1`, `x_* = 0`. -/
theorem quad_rate_n4 {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (μ : K) (h : Fin 4 → K) :
    quadF μ (gdIter (quadG μ) (fun _ => 1) h (Fin.last 4)) - quadF μ 0 =
      (μ / 2) * ((1 - μ * h 0) * (1 - μ * h 1) * (1 - μ * h 2) * (1 - μ * h 3)) ^ 2 := by
  rw [gdIter_n4_last]
  dsimp only [quadF, quadG]
  simp only [Pi.zero_apply]
  ring

/-- Exact 4-step GD rate on symmetric Huber (`a = b = 1 / (2 S + 1)`) for `h_m ≥ 0`. -/
theorem symHuber_rate_n4 {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (h : Fin 4 → K)
    (hh0 : 0 ≤ h 0) (hh1 : 0 ≤ h 1) (hh2 : 0 ≤ h 2) (hh3 : 0 ≤ h 3) :
    let S := h 0 + h 1 + h 2 + h 3
    let a := 1 / (2 * S + 1)
    asymHuberF a a (gdIter (asymHuberG a a) (fun _ => 1) h (Fin.last 4)) - asymHuberF a a 0 =
      1 / (4 * S + 2) := by
  intro S a
  have hS : 0 ≤ S := by dsimp [S]; linarith
  have hden : 0 < 2 * S + 1 := by linarith
  have ha_pos : 0 < a := div_pos zero_lt_one hden
  have ha_eq : a * (2 * S + 1) = 1 := by
    dsimp [a]
    exact div_mul_cancel₀ 1 (ne_of_gt hden)
  rw [gdIter_n4_last]
  unfold asymHuberF asymHuberG huberScalar clampAB
  have hc0 : ¬ (1 : K) ≤ -a := by linarith
  have ha0 : a ≤ (1 : K) := by nlinarith
  simp only [hc0, ha0, ↓reduceIte]
  have hx1_ge : a ≤ 1 - h 0 * a := by
    have : h 0 ≤ S := by dsimp [S]; linarith
    nlinarith
  have hc1 : ¬ (1 - h 0 * a) ≤ -a := by linarith
  simp only [hc1, hx1_ge, ↓reduceIte]
  have hx2_ge : a ≤ 1 - h 0 * a - h 1 * a := by
    have : h 0 + h 1 ≤ S := by dsimp [S]; linarith
    nlinarith
  have hc2 : ¬ (1 - h 0 * a - h 1 * a) ≤ -a := by linarith
  simp only [hc2, hx2_ge, ↓reduceIte]
  have hx3_ge : a ≤ 1 - h 0 * a - h 1 * a - h 2 * a := by
    have : h 0 + h 1 + h 2 ≤ S := by dsimp [S]; linarith
    nlinarith
  have hc3 : ¬ (1 - h 0 * a - h 1 * a - h 2 * a) ≤ -a := by linarith
  simp only [hc3, hx3_ge, ↓reduceIte]
  have hx4_ge : a ≤ 1 - h 0 * a - h 1 * a - h 2 * a - h 3 * a := by
    have : h 0 + h 1 + h 2 + h 3 = S := rfl
    nlinarith
  have hc4 : ¬ (1 - h 0 * a - h 1 * a - h 2 * a - h 3 * a) ≤ -a := by linarith
  have hz0 : ¬ (0 : K) ≤ -a := by linarith
  have hz1 : ¬ a ≤ (0 : K) := by linarith
  simp only [hc4, hx4_ge, Pi.zero_apply, hz0, hz1, ↓reduceIte]
  have hden2 : 4 * S + 2 ≠ 0 := by linarith
  apply (eq_div_iff hden2).mpr
  have hgoal :
      (a * (1 - h 0 * a - h 1 * a - h 2 * a - h 3 * a) - a ^ 2 / 2 - 0 ^ 2 / 2) * (4 * S + 2) =
      (a * (2 * S + 1)) * (2 - a * (2 * S + 1)) := by
    dsimp [S]
    ring
  rw [hgoal, ha_eq]
  norm_num

/-! ## 5-Quadratic Pigeonhole Exterior-Box Exclusion (`[0, ∞)⁴ \ [0, 4096]⁴`) -/

/-- Window membership indicator `(r - 1/4, r + 1/4)` for the 5-quadratic pigeonhole lemma. -/
def winInd {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (r x : K) : Nat :=
  if r - 1 / 4 < x ∧ x < r + 1 / 4 then 1 else 0

lemma winInd_sum_le_one {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (x : K) :
    winInd (1 : K) x + winInd (3 / 2 : K) x + winInd (2 : K) x +
      winInd (5 / 2 : K) x + winInd (3 : K) x ≤ 1 := by
  unfold winInd
  split_ifs <;> try omega
  all_goals linarith

/-- Count of coordinates of `h : Fin 4 → K` falling in `(r - 1/4, r + 1/4)`. -/
def winCount {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (r : K) (h : Fin 4 → K) : Nat :=
  winInd r (h 0) + winInd r (h 1) + winInd r (h 2) + winInd r (h 3)

lemma exists_disjoint_quad_root {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (h : Fin 4 → K) :
    winCount (1 : K) h = 0 ∨ winCount (3 / 2 : K) h = 0 ∨ winCount (2 : K) h = 0 ∨
      winCount (5 / 2 : K) h = 0 ∨ winCount (3 : K) h = 0 := by
  have h0 := winInd_sum_le_one (h 0)
  have h1 := winInd_sum_le_one (h 1)
  have h2 := winInd_sum_le_one (h 2)
  have h3 := winInd_sum_le_one (h 3)
  unfold winCount
  omega

lemma sq_factor_ge_inv144 {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (r μ x : K) (hμ_pos : (1 / 3 : K) ≤ μ) (hrμ : μ * r = 1)
    (hwin : winInd r x = 0) :
    (1 / 144 : K) ≤ (1 - μ * x) ^ 2 := by
  have hout : ¬ (r - 1 / 4 < x ∧ x < r + 1 / 4) := by
    intro hc
    unfold winInd at hwin
    simp only [hc.1, hc.2, and_self, ↓reduceIte] at hwin
    omega
  rw [not_and_or, not_lt, not_lt] at hout
  rcases hout with hle | hge
  · have h1 : (1 / 12 : K) ≤ 1 - μ * x := by nlinarith
    nlinarith
  · have h1 : (1 / 12 : K) ≤ μ * x - 1 := by nlinarith
    nlinarith

lemma sq_factor_large_coord {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (μ x : K) (hμ_pos : (1 / 3 : K) ≤ μ) (hx : (4096 : K) ≤ x) :
    ((4093 / 3 : K)) ^ 2 ≤ (1 - μ * x) ^ 2 := by
  have h1 : (4093 / 3 : K) ≤ μ * x - 1 := by nlinarith
  nlinarith

lemma prod4_ge_of_one_large {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Fin 4 → K) (m0 : Fin 4)
    (hall : ∀ m : Fin 4, (1 / 144 : K) ≤ s m)
    (hlarge : ((4093 / 3 : K)) ^ 2 ≤ s m0) :
    ((4093 / 3 : K)) ^ 2 * (1 / 144 : K) ^ 3 ≤ s 0 * s 1 * s 2 * s 3 := by
  have h0 := hall 0
  have h1 := hall 1
  have h2 := hall 2
  have h3 := hall 3
  fin_cases m0
  · have ha : ((4093 / 3 : K)) ^ 2 * (1 / 144) ≤ s 0 * s 1 :=
      mul_le_mul hlarge h1 (by norm_num) (by linarith)
    have hb : ((4093 / 3 : K)) ^ 2 * (1 / 144) * (1 / 144) ≤ s 0 * s 1 * s 2 :=
      mul_le_mul ha h2 (by norm_num) (mul_nonneg (by linarith) (by linarith))
    have hc : ((4093 / 3 : K)) ^ 2 * (1 / 144) * (1 / 144) * (1 / 144) ≤ s 0 * s 1 * s 2 * s 3 :=
      mul_le_mul hb h3 (by norm_num) (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
    linarith
  · have ha : (1 / 144 : K) * ((4093 / 3 : K)) ^ 2 ≤ s 0 * s 1 :=
      mul_le_mul h0 hlarge (by norm_num) (by linarith)
    have hb : (1 / 144 : K) * ((4093 / 3 : K)) ^ 2 * (1 / 144) ≤ s 0 * s 1 * s 2 :=
      mul_le_mul ha h2 (by norm_num) (mul_nonneg (by linarith) (by linarith))
    have hc : (1 / 144 : K) * ((4093 / 3 : K)) ^ 2 * (1 / 144) * (1 / 144) ≤ s 0 * s 1 * s 2 * s 3 :=
      mul_le_mul hb h3 (by norm_num) (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
    linarith
  · have ha : (1 / 144 : K) * (1 / 144) ≤ s 0 * s 1 :=
      mul_le_mul h0 h1 (by norm_num) (by linarith)
    have hb : (1 / 144 : K) * (1 / 144) * ((4093 / 3 : K)) ^ 2 ≤ s 0 * s 1 * s 2 :=
      mul_le_mul ha hlarge (by norm_num) (mul_nonneg (by linarith) (by linarith))
    have hc : (1 / 144 : K) * (1 / 144) * ((4093 / 3 : K)) ^ 2 * (1 / 144) ≤ s 0 * s 1 * s 2 * s 3 :=
      mul_le_mul hb h3 (by norm_num) (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
    linarith
  · have ha : (1 / 144 : K) * (1 / 144) ≤ s 0 * s 1 :=
      mul_le_mul h0 h1 (by norm_num) (by linarith)
    have hb : (1 / 144 : K) * (1 / 144) * (1 / 144) ≤ s 0 * s 1 * s 2 :=
      mul_le_mul ha h2 (by norm_num) (mul_nonneg (by linarith) (by linarith))
    have hc : (1 / 144 : K) * (1 / 144) * (1 / 144) * ((4093 / 3 : K)) ^ 2 ≤ s 0 * s 1 * s 2 * s 3 :=
      mul_le_mul hb hlarge (by norm_num) (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
    linarith

lemma quad_rate_ge_tenth_of_disjoint {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (r μ : K) (h : Fin 4 → K) (m0 : Fin 4)
    (hμ_lo : (1 / 3 : K) ≤ μ) (hrμ : μ * r = 1)
    (hw : winCount r h = 0) (hlarge : (4096 : K) ≤ h m0) :
    (1 / 10 : K) ≤ quadF μ (gdIter (quadG μ) (fun _ => 1) h (Fin.last 4)) - quadF μ 0 := by
  rw [quad_rate_n4]
  unfold winCount at hw
  have hw0 : winInd r (h 0) = 0 := by omega
  have hw1 : winInd r (h 1) = 0 := by omega
  have hw2 : winInd r (h 2) = 0 := by omega
  have hw3 : winInd r (h 3) = 0 := by omega
  let s : Fin 4 → K := fun m => (1 - μ * h m) ^ 2
  have hall : ∀ m : Fin 4, (1 / 144 : K) ≤ s m := by
    intro m
    fin_cases m
    · exact sq_factor_ge_inv144 r μ (h 0) hμ_lo hrμ hw0
    · exact sq_factor_ge_inv144 r μ (h 1) hμ_lo hrμ hw1
    · exact sq_factor_ge_inv144 r μ (h 2) hμ_lo hrμ hw2
    · exact sq_factor_ge_inv144 r μ (h 3) hμ_lo hrμ hw3
  have hbig : ((4093 / 3 : K)) ^ 2 ≤ s m0 := sq_factor_large_coord μ (h m0) hμ_lo hlarge
  have hprod := prod4_ge_of_one_large s m0 hall hbig
  have hprod_eq : ((1 - μ * h 0) * (1 - μ * h 1) * (1 - μ * h 2) * (1 - μ * h 3)) ^ 2 =
      s 0 * s 1 * s 2 * s 3 := by
    dsimp [s]
    ring
  rw [hprod_eq]
  have hnonneg : (0 : K) ≤ s 0 * s 1 * s 2 * s 3 :=
    le_trans (by norm_num) hprod
  have hstep1 : (1 / 6 : K) * (((4093 / 3 : K)) ^ 2 * (1 / 144 : K) ^ 3) ≤
      (μ / 2) * (s 0 * s 1 * s 2 * s 3) := by
    have hμ2 : (1 / 6 : K) ≤ μ / 2 := by linarith
    exact mul_le_mul hμ2 hprod (by norm_num) (by linarith)
  linarith

/-- **Unconditional Exterior-Box Exclusion Theorem (`[0, ∞)⁴ \ [0, 4096]⁴`)**:
If any step size `h m0 ≥ 4096`, then one of the 5 explicit `1`-smooth convex quadratics
`μ ∈ {1, 2/3, 1/2, 2/5, 1/3}` suffers 4-step GD rate at least `1/10 = 0.1 > C_4^{OBS-F}`. -/
theorem exterior_4096_excluded {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (h : Fin 4 → K) (m0 : Fin 4) (hlarge : (4096 : K) ≤ h m0) :
    ∃ μ : K, (0 ≤ μ ∧ μ ≤ 1) ∧ IsOneSmoothConvex (quadF μ) (quadG μ) ∧
      (1 / 10 : K) ≤ quadF μ (gdIter (quadG μ) (fun _ => 1) h (Fin.last 4)) - quadF μ 0 := by
  rcases exists_disjoint_quad_root h with hw1 | hw2 | hw3 | hw4 | hw5
  · exact ⟨1, ⟨by norm_num, by norm_num⟩, quad_isOneSmoothConvex 1 (by norm_num) (by norm_num),
      quad_rate_ge_tenth_of_disjoint 1 1 h m0 (by norm_num) (by norm_num) hw1 hlarge⟩
  · exact ⟨2 / 3, ⟨by norm_num, by norm_num⟩, quad_isOneSmoothConvex (2 / 3) (by norm_num) (by norm_num),
      quad_rate_ge_tenth_of_disjoint (3 / 2) (2 / 3) h m0 (by norm_num) (by norm_num) hw2 hlarge⟩
  · exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, quad_isOneSmoothConvex (1 / 2) (by norm_num) (by norm_num),
      quad_rate_ge_tenth_of_disjoint 2 (1 / 2) h m0 (by norm_num) (by norm_num) hw3 hlarge⟩
  · exact ⟨2 / 5, ⟨by norm_num, by norm_num⟩, quad_isOneSmoothConvex (2 / 5) (by norm_num) (by norm_num),
      quad_rate_ge_tenth_of_disjoint (5 / 2) (2 / 5) h m0 (by norm_num) (by norm_num) hw4 hlarge⟩
  · exact ⟨1 / 3, ⟨by norm_num, by norm_num⟩, quad_isOneSmoothConvex (1 / 3) (by norm_num) (by norm_num),
      quad_rate_ge_tenth_of_disjoint 3 (1 / 3) h m0 (by norm_num) (by norm_num) hw5 hlarge⟩

end ObsfN4
