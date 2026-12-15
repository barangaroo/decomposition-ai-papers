/-
The statements of `fifteen_circle_packing_in_circle_bound` and `least_fifteen_circle_packing_in_circle`
restated here are copied from `FormalConjectures/Wikipedia/SquarePacking.lean` (formal-conjectures
commit b1ab51f67039b7e5a8a2836ebc23b9bb90705369), Copyright 2025 The Formal Conjectures Authors,
Apache License 2.0 (https://www.apache.org/licenses/LICENSE-2.0). See NOTICE.
-/
import Circles15.Defs

/-!
# Exact Upper Bound: Pirl's 15-circle packing in `Circle R_15`

We construct the explicit `D_5`-symmetric 5 + 10 configuration of 15 unit circles inside
`Circle (1 + NNReal.sqrt (6 + 2 / NNReal.sqrt 5 + 4 * NNReal.sqrt (1 + 2 / NNReal.sqrt 5)))`,
proving `SquarePacking.fifteen_circle_packing_in_circle_bound` with zero `sorry`.
-/

namespace Circles15

open EuclideanGeometry SquarePacking
open scoped NNReal

/-! ### Exact 5th-root-of-unity rotation constants -/

private noncomputable def c1 : ℝ := (Real.sqrt 5 - 1) / 4
private noncomputable def s1 : ℝ := Real.sqrt (10 + 2 * Real.sqrt 5) / 4
private noncomputable def c2 : ℝ := (-Real.sqrt 5 - 1) / 4
private noncomputable def s2 : ℝ := Real.sqrt (10 - 2 * Real.sqrt 5) / 4

private lemma s1_pos : 0 < s1 := by
  unfold s1; positivity

private lemma s2_pos : 0 < s2 := by
  unfold s2
  have h : 0 < 10 - 2 * Real.sqrt 5 := by linarith [sqrt5_lt]
  positivity

private lemma c1_sq_add_s1_sq : c1 ^ 2 + s1 ^ 2 = 1 := by
  unfold c1 s1
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs : Real.sqrt (10 + 2 * Real.sqrt 5) ^ 2 = 10 + 2 * Real.sqrt 5 :=
    Real.sq_sqrt (by positivity)
  nlinarith

private lemma c2_sq_add_s2_sq : c2 ^ 2 + s2 ^ 2 = 1 := by
  unfold c2 s2
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs : Real.sqrt (10 - 2 * Real.sqrt 5) ^ 2 = 10 - 2 * Real.sqrt 5 :=
    Real.sq_sqrt (by linarith [sqrt5_lt])
  nlinarith

private lemma s1_mul_s2 : s1 * s2 = Real.sqrt 5 / 4 := by
  have hsq : (s1 * s2) ^ 2 = (Real.sqrt 5 / 4) ^ 2 := by
    unfold s1 s2
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hs1 : Real.sqrt (10 + 2 * Real.sqrt 5) ^ 2 = 10 + 2 * Real.sqrt 5 :=
      Real.sq_sqrt (by positivity)
    have hs2 : Real.sqrt (10 - 2 * Real.sqrt 5) ^ 2 = 10 - 2 * Real.sqrt 5 :=
      Real.sq_sqrt (by linarith [sqrt5_lt])
    have hprod : (Real.sqrt (10 + 2 * Real.sqrt 5) * Real.sqrt (10 - 2 * Real.sqrt 5)) ^ 2 = 80 := by
      calc (Real.sqrt (10 + 2 * Real.sqrt 5) * Real.sqrt (10 - 2 * Real.sqrt 5)) ^ 2
          = Real.sqrt (10 + 2 * Real.sqrt 5) ^ 2 * Real.sqrt (10 - 2 * Real.sqrt 5) ^ 2 := by ring
        _ = (10 + 2 * Real.sqrt 5) * (10 - 2 * Real.sqrt 5) := by rw [hs1, hs2]
        _ = 100 - 4 * Real.sqrt 5 ^ 2 := by ring
        _ = 80 := by rw [h5]; norm_num
    nlinarith
  have hpos1 : 0 < s1 * s2 := mul_pos s1_pos s2_pos
  have hpos2 : 0 < Real.sqrt 5 / 4 := by positivity
  nlinarith

private lemma h5_mul_s1 : h5 * s1 = 1 + c1 := by
  have hsq : (h5 * s1) ^ 2 = (1 + c1) ^ 2 := by
    have h5s : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hs1 : Real.sqrt (10 + 2 * Real.sqrt 5) ^ 2 = 10 + 2 * Real.sqrt 5 :=
      Real.sq_sqrt (by positivity)
    have h1 : h5 ^ 2 * Real.sqrt 5 = Real.sqrt 5 + 2 := by
      rw [h5_sq]; field_simp [sqrt5_pos.ne']
    have h2 : s1 ^ 2 = (10 + 2 * Real.sqrt 5) / 16 := by
      unfold s1; rw [div_pow, hs1]; norm_num
    have h3 : (1 + c1) ^ 2 = (14 + 6 * Real.sqrt 5) / 16 := by
      unfold c1; nlinarith [h5s]
    have hmul : (h5 * s1) ^ 2 * Real.sqrt 5 = (1 + c1) ^ 2 * Real.sqrt 5 := by
      calc (h5 * s1) ^ 2 * Real.sqrt 5
          = (h5 ^ 2 * Real.sqrt 5) * s1 ^ 2 := by ring
        _ = (Real.sqrt 5 + 2) * ((10 + 2 * Real.sqrt 5) / 16) := by rw [h1, h2]
        _ = (14 + 6 * Real.sqrt 5) / 16 * Real.sqrt 5 := by nlinarith [h5s]
        _ = (1 + c1) ^ 2 * Real.sqrt 5 := by rw [h3]
    exact mul_right_cancel₀ sqrt5_pos.ne' hmul
  have hc1_pos : 0 < 1 + c1 := by unfold c1; linarith [sqrt5_gt]
  have hpos1 : 0 < h5 * s1 := mul_pos h5_pos s1_pos
  nlinarith

private lemma h5_mul_one_sub_c1 : h5 * (1 - c1) = s1 := by
  have h1 : h5 * (1 - c1) * s1 = s1 * s1 := by
    calc h5 * (1 - c1) * s1 = (h5 * s1) * (1 - c1) := by ring
      _ = (1 + c1) * (1 - c1) := by rw [h5_mul_s1]
      _ = 1 - c1 ^ 2 := by ring
      _ = s1 * s1 := by linarith [c1_sq_add_s1_sq]
  exact mul_right_cancel₀ s1_pos.ne' h1

private lemma cos_double_c1 : c1 ^ 2 - s1 ^ 2 = c2 := by
  unfold c1 s1 c2
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs1 : Real.sqrt (10 + 2 * Real.sqrt 5) ^ 2 = 10 + 2 * Real.sqrt 5 :=
    Real.sq_sqrt (by positivity)
  nlinarith

private lemma sin_double_c1 : 2 * c1 * s1 = s2 := by
  have h1 : (2 * c1 * s1) * s1 = s2 * s1 := by
    have hs1 : s1 ^ 2 = (10 + 2 * Real.sqrt 5) / 16 := by
      unfold s1
      rw [div_pow, Real.sq_sqrt (by positivity)]; norm_num
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    calc (2 * c1 * s1) * s1 = 2 * c1 * s1 ^ 2 := by ring
      _ = 2 * ((Real.sqrt 5 - 1) / 4) * ((10 + 2 * Real.sqrt 5) / 16) := by rw [hs1]; rfl
      _ = Real.sqrt 5 / 4 := by nlinarith [h5]
      _ = s2 * s1 := by linarith [s1_mul_s2]
  exact mul_right_cancel₀ s1_pos.ne' h1

private lemma cos_triple_c1 : c1 * c2 - s1 * s2 = c2 := by
  unfold c1 c2
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith [s1_mul_s2]

private lemma sin_triple_c1 : s1 * c2 + c1 * s2 = -s2 := by
  have h1 : (s1 * c2 + c1 * s2) * s1 = (-s2) * s1 := by
    have hs1 : s1 ^ 2 = (10 + 2 * Real.sqrt 5) / 16 := by
      unfold s1; rw [div_pow, Real.sq_sqrt (by positivity)]; norm_num
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    calc (s1 * c2 + c1 * s2) * s1
        = c2 * s1 ^ 2 + c1 * (s1 * s2) := by ring
      _ = ((-Real.sqrt 5 - 1) / 4) * ((10 + 2 * Real.sqrt 5) / 16) +
          ((Real.sqrt 5 - 1) / 4) * (Real.sqrt 5 / 4) := by rw [hs1, s1_mul_s2]; rfl
      _ = -(Real.sqrt 5 / 4) := by nlinarith [h5]
      _ = (-s2) * s1 := by linarith [s1_mul_s2]
  exact mul_right_cancel₀ s1_pos.ne' h1

private lemma cos_diff_c1_c2 : c1 * c2 + s1 * s2 = c1 := by
  unfold c1 c2
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith [s1_mul_s2]

private lemma cos_double_c2 : c2 ^ 2 - s2 ^ 2 = c1 := by
  unfold c1 c2
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs2 : s2 ^ 2 = (10 - 2 * Real.sqrt 5) / 16 := by
    unfold s2; rw [div_pow, Real.sq_sqrt (by linarith [sqrt5_lt])]; norm_num
  nlinarith

private lemma sin_diff_c1_c2 : c1 * s2 - s1 * c2 = s1 := by
  have h1 : (c1 * s2 - s1 * c2) * s1 = s1 * s1 := by
    have hs1 : s1 ^ 2 = (10 + 2 * Real.sqrt 5) / 16 := by
      unfold s1; rw [div_pow, Real.sq_sqrt (by positivity)]; norm_num
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    calc (c1 * s2 - s1 * c2) * s1
        = c1 * (s1 * s2) - c2 * s1 ^ 2 := by ring
      _ = ((Real.sqrt 5 - 1) / 4) * (Real.sqrt 5 / 4) -
          ((-Real.sqrt 5 - 1) / 4) * ((10 + 2 * Real.sqrt 5) / 16) := by rw [hs1, s1_mul_s2]; rfl
      _ = (10 + 2 * Real.sqrt 5) / 16 := by nlinarith [h5]
      _ = s1 * s1 := by linarith [hs1]
  exact mul_right_cancel₀ s1_pos.ne' h1

private lemma sin_double_c2 : -2 * c2 * s2 = s1 := by
  have h1 : (-2 * c2 * s2) * s1 = s1 * s1 := by
    have hs1 : s1 ^ 2 = (10 + 2 * Real.sqrt 5) / 16 := by
      unfold s1; rw [div_pow, Real.sq_sqrt (by positivity)]; norm_num
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    calc (-2 * c2 * s2) * s1
        = -2 * c2 * (s1 * s2) := by ring
      _ = -2 * ((-Real.sqrt 5 - 1) / 4) * (Real.sqrt 5 / 4) := by rw [s1_mul_s2]; rfl
      _ = (10 + 2 * Real.sqrt 5) / 16 := by nlinarith [h5]
      _ = s1 * s1 := by linarith [hs1]
  exact mul_right_cancel₀ s1_pos.ne' h1

/-! ### Crude bounds on `c1, s1, c2, s2` for non-contact pairs -/

private lemma c1_gt : (309 : ℝ) / 1000 < c1 := by unfold c1; linarith [sqrt5_gt]
private lemma c1_lt : c1 < (310 : ℝ) / 1000 := by unfold c1; linarith [sqrt5_lt]
private lemma s1_sq_eq : s1 ^ 2 = (10 + 2 * Real.sqrt 5) / 16 := by
  unfold s1; rw [div_pow, Real.sq_sqrt (by positivity)]; norm_num
private lemma s2_sq_eq : s2 ^ 2 = (10 - 2 * Real.sqrt 5) / 16 := by
  unfold s2; rw [div_pow, Real.sq_sqrt (by linarith [sqrt5_lt])]; norm_num

private lemma s1_gt : (951 : ℝ) / 1000 < s1 := by
  have h1 : ((951 : ℝ) / 1000) ^ 2 < s1 ^ 2 := by rw [s1_sq_eq]; linarith [sqrt5_gt]
  nlinarith [s1_pos]
private lemma s1_lt : s1 < (952 : ℝ) / 1000 := by
  have h1 : s1 ^ 2 < ((952 : ℝ) / 1000) ^ 2 := by rw [s1_sq_eq]; linarith [sqrt5_lt]
  nlinarith [s1_pos]
private lemma c2_gt : (-810 : ℝ) / 1000 < c2 := by unfold c2; linarith [sqrt5_lt]
private lemma c2_lt : c2 < (-809 : ℝ) / 1000 := by unfold c2; linarith [sqrt5_gt]
private lemma s2_gt : (587 : ℝ) / 1000 < s2 := by
  have h1 : ((587 : ℝ) / 1000) ^ 2 < s2 ^ 2 := by rw [s2_sq_eq]; linarith [sqrt5_lt]
  nlinarith [s2_pos]
private lemma s2_lt : s2 < (588 : ℝ) / 1000 := by
  have h1 : s2 ^ 2 < ((588 : ℝ) / 1000) ^ 2 := by rw [s2_sq_eq]; linarith [sqrt5_gt]
  nlinarith [s2_pos]

private lemma c1_h5_lo : (425 : ℝ) / 1000 < c1 * h5 := by nlinarith [c1_gt, h5_gt]
private lemma c1_h5_hi : c1 * h5 < (427 : ℝ) / 1000 := by nlinarith [c1_lt, h5_lt, c1_gt, h5_gt]
private lemma s1_h5_lo : (1308 : ℝ) / 1000 < s1 * h5 := by nlinarith [s1_gt, h5_gt]
private lemma s1_h5_hi : s1 * h5 < (1311 : ℝ) / 1000 := by nlinarith [s1_lt, h5_lt, s1_gt, h5_gt]
private lemma c2_h5_lo : (-1116 : ℝ) / 1000 < c2 * h5 := by nlinarith [c2_gt, c2_lt, h5_gt, h5_lt]
private lemma c2_h5_hi : c2 * h5 < (-1113 : ℝ) / 1000 := by nlinarith [c2_gt, c2_lt, h5_gt, h5_lt]
private lemma s2_h5_lo : (807 : ℝ) / 1000 < s2 * h5 := by nlinarith [s2_gt, h5_gt]
private lemma s2_h5_hi : s2 * h5 < (810 : ℝ) / 1000 := by nlinarith [s2_lt, h5_lt, s2_gt, h5_gt]

/-! ### Explicit 15 centers via 5-fold rotation -/

private noncomputable def mkVec (x y : ℝ) : ℝ² :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

private lemma mkVec_apply_zero (x y : ℝ) : mkVec x y 0 = x := rfl
private lemma mkVec_apply_one (x y : ℝ) : mkVec x y 1 = y := rfl

private lemma mkVec_norm_sq (x y : ℝ) : ‖mkVec x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [norm_sq_eq_sum_sq]; rfl

private lemma mkVec_sub_norm_sq (x₁ y₁ x₂ y₂ : ℝ) :
    ‖mkVec x₁ y₁ - mkVec x₂ y₂‖ ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [norm_sq_eq_sum_sq]
  simp [mkVec]

private noncomputable def rotCos : Fin 5 → ℝ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => c1
  | ⟨2, _⟩ => c2
  | ⟨3, _⟩ => c2
  | ⟨4, _⟩ => c1

private noncomputable def rotSin : Fin 5 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => s1
  | ⟨2, _⟩ => s2
  | ⟨3, _⟩ => -s2
  | ⟨4, _⟩ => -s1

private noncomputable def baseX : Fin 3 → ℝ
  | ⟨0, _⟩ => h5
  | ⟨1, _⟩ => h5 + 2
  | ⟨2, _⟩ => h5 + 2

private noncomputable def baseY : Fin 3 → ℝ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => -1
  | ⟨2, _⟩ => 1

private noncomputable def pirlCenter (i : Fin 15) : ℝ² :=
  let k : Fin 5 := ⟨i.val / 3, by omega⟩
  let j : Fin 3 := ⟨i.val % 3, by omega⟩
  let cx := rotCos k
  let sx := rotSin k
  let bx := baseX j
  let by_ := baseY j
  mkVec (cx * bx - sx * by_) (sx * bx + cx * by_)

private lemma rot_unit (k : Fin 5) : rotCos k ^ 2 + rotSin k ^ 2 = 1 := by
  fin_cases k
  · simp [rotCos, rotSin]
  · exact c1_sq_add_s1_sq
  · exact c2_sq_add_s2_sq
  · simp [rotCos, rotSin]; exact c2_sq_add_s2_sq
  · simp [rotCos, rotSin]; exact c1_sq_add_s1_sq

private lemma rot_cos_sub (k₁ k₂ : Fin 5) :
    rotCos k₁ * rotCos k₂ + rotSin k₁ * rotSin k₂ = rotCos (k₂ - k₁) := by
  fin_cases k₁ <;> fin_cases k₂ <;>
    simp only [Fin.sub_def, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMod, rotCos, rotSin] <;>
    nlinarith [c1_sq_add_s1_sq, c2_sq_add_s2_sq, cos_double_c1, cos_triple_c1,
      cos_diff_c1_c2, cos_double_c2, s1_mul_s2]

private lemma rot_sin_sub (k₁ k₂ : Fin 5) :
    rotCos k₁ * rotSin k₂ - rotSin k₁ * rotCos k₂ = rotSin (k₂ - k₁) := by
  fin_cases k₁ <;> fin_cases k₂ <;>
    simp only [Fin.sub_def, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMod, rotCos, rotSin] <;>
    nlinarith [c1_sq_add_s1_sq, c2_sq_add_s2_sq, sin_double_c1, sin_triple_c1,
      sin_diff_c1_c2, sin_double_c2, s1_mul_s2]

private lemma dist_sq_rot_eq (k₁ k₂ : Fin 5) (j₁ j₂ : Fin 3) :
    ‖mkVec (rotCos k₁ * baseX j₁ - rotSin k₁ * baseY j₁)
           (rotSin k₁ * baseX j₁ + rotCos k₁ * baseY j₁) -
     mkVec (rotCos k₂ * baseX j₂ - rotSin k₂ * baseY j₂)
           (rotSin k₂ * baseX j₂ + rotCos k₂ * baseY j₂)‖ ^ 2 =
    (baseX j₁ - (rotCos (k₂ - k₁) * baseX j₂ - rotSin (k₂ - k₁) * baseY j₂)) ^ 2 +
    (baseY j₁ - (rotSin (k₂ - k₁) * baseX j₂ + rotCos (k₂ - k₁) * baseY j₂)) ^ 2 := by
  rw [mkVec_sub_norm_sq]
  have hu1 := rot_unit k₁
  have hu2 := rot_unit k₂
  have hu3 := rot_unit (k₂ - k₁)
  have hc := rot_cos_sub k₁ k₂
  have hs := rot_sin_sub k₁ k₂
  linear_combination
    (baseX j₁ ^ 2 + baseY j₁ ^ 2) * hu1 +
    (baseX j₂ ^ 2 + baseY j₂ ^ 2) * (hu2 - hu3) -
    2 * (baseX j₁ * baseX j₂ + baseY j₁ * baseY j₂) * hc -
    2 * (baseY j₁ * baseX j₂ - baseX j₁ * baseY j₂) * hs

private lemma dist_sq_base_ge_four (d : Fin 5) (j₁ j₂ : Fin 3) (hne : d ≠ 0 ∨ j₁ ≠ j₂) :
    4 ≤ (baseX j₁ - (rotCos d * baseX j₂ - rotSin d * baseY j₂)) ^ 2 +
        (baseY j₁ - (rotSin d * baseX j₂ + rotCos d * baseY j₂)) ^ 2 := by
  -- Reduce d = 3, 4 by negating d and swapping j₁ ↔ j₂!
  suffices h012 : ∀ (d : Fin 5), d.val ≤ 2 → ∀ j₁ j₂ : Fin 3, (d ≠ 0 ∨ j₁ ≠ j₂) →
      4 ≤ (baseX j₁ - (rotCos d * baseX j₂ - rotSin d * baseY j₂)) ^ 2 +
          (baseY j₁ - (rotSin d * baseX j₂ + rotCos d * baseY j₂)) ^ 2 by
    by_cases hd : d.val ≤ 2
    · exact h012 d hd j₁ j₂ hne
    · have hd' : (-d).val ≤ 2 := by fin_cases d <;> simp_all <;> decide
      have hne' : -d ≠ 0 ∨ j₂ ≠ j₁ := by
        rcases hne with h | h
        · left; intro h0; exact h (by simpa using congrArg Neg.neg h0)
        · right; exact h.symm
      have hswap := h012 (-d) hd' j₂ j₁ hne'
      have hrc : rotCos (-d) = rotCos d := by
        fin_cases d <;> simp only [Fin.neg_def, Nat.reduceSub, Nat.reduceMod, rotCos]
      have hrs : rotSin (-d) = -rotSin d := by
        fin_cases d <;> simp only [Fin.neg_def, Nat.reduceSub, Nat.reduceMod, rotSin, neg_zero, neg_neg]
      have hu := rot_unit d
      rw [hrc, hrs] at hswap
      have heq : (baseX j₁ - (rotCos d * baseX j₂ - rotSin d * baseY j₂)) ^ 2 +
          (baseY j₁ - (rotSin d * baseX j₂ + rotCos d * baseY j₂)) ^ 2 =
          (baseX j₂ - (rotCos d * baseX j₁ - -rotSin d * baseY j₁)) ^ 2 +
          (baseY j₂ - (-rotSin d * baseX j₁ + rotCos d * baseY j₁)) ^ 2 := by
        linear_combination (baseX j₂ ^ 2 + baseY j₂ ^ 2 - baseX j₁ ^ 2 - baseY j₁ ^ 2) * hu
      linarith
  intro d hd j₁ j₂ hne
  fin_cases d
  · -- d = 0
    fin_cases j₁ <;> fin_cases j₂ <;> simp [baseX, baseY, rotCos, rotSin] at hne ⊢ <;> norm_num
  · -- d = 1: exact contacts at (0,0) and (0,1); all other 7 pairs > 5.5
    fin_cases j₁ <;> fin_cases j₂ <;> simp only [baseX, baseY, rotCos, rotSin]
    · -- (0,0): exact 4
      have hA : h5 - (c1 * h5 - s1 * 1) = 2 * s1 := by linarith [h5_mul_one_sub_c1]
      have hB : 1 - (s1 * h5 + c1 * 1) = -2 * c1 := by linarith [h5_mul_s1]
      rw [hA, hB]; nlinarith [c1_sq_add_s1_sq]
    · -- (0,1): exact 4
      have hA : h5 - (c1 * (h5 + 2) - s1 * (-1)) = -2 * c1 := by linarith [h5_mul_one_sub_c1]
      have hB : 1 - (s1 * (h5 + 2) + c1 * (-1)) = -2 * s1 := by linarith [h5_mul_s1]
      rw [hA, hB]; nlinarith [c1_sq_add_s1_sq]
    · -- (0,2): 8
      nlinarith [h5_gt, h5_lt, c1_gt, c1_lt, s1_gt, s1_lt, c1_h5_lo, c1_h5_hi, s1_h5_lo, s1_h5_hi]
    · -- (1,0): 22.08
      nlinarith [h5_gt, h5_lt, c1_gt, c1_lt, s1_gt, s1_lt, c1_h5_lo, c1_h5_hi, s1_h5_lo, s1_h5_hi]
    · -- (1,1): 17.13
      nlinarith [h5_gt, h5_lt, c1_gt, c1_lt, s1_gt, s1_lt, c1_h5_lo, c1_h5_hi, s1_h5_lo, s1_h5_hi]
    · -- (1,2): 31.21
      nlinarith [h5_gt, h5_lt, c1_gt, c1_lt, s1_gt, s1_lt, c1_h5_lo, c1_h5_hi, s1_h5_lo, s1_h5_hi]
    · -- (2,0): 15.60
      nlinarith [h5_gt, h5_lt, c1_gt, c1_lt, s1_gt, s1_lt, c1_h5_lo, c1_h5_hi, s1_h5_lo, s1_h5_hi]
    · -- (2,1): 5.527
      nlinarith [h5_gt, h5_lt, c1_gt, c1_lt, s1_gt, s1_lt, c1_h5_lo, c1_h5_hi, s1_h5_lo, s1_h5_hi]
    · -- (2,2): 17.13
      nlinarith [h5_gt, h5_lt, c1_gt, c1_lt, s1_gt, s1_lt, c1_h5_lo, c1_h5_hi, s1_h5_lo, s1_h5_hi]
  · -- d = 2: all 9 pairs >= 10.47
    fin_cases j₁ <;> fin_cases j₂ <;> simp only [baseX, baseY, rotCos, rotSin] <;>
      nlinarith [h5_gt, h5_lt, c2_gt, c2_lt, s2_gt, s2_lt, c2_h5_lo, c2_h5_hi, s2_h5_lo, s2_h5_hi]
  · simp at hd
  · simp at hd

/-- Exact upper bound: 15 unit circles pack into `Circle R_15`. -/
theorem fifteen_circle_packing_in_circle_bound :
    Nonempty (Packing 15 UnitCircle
      (Circle (1 + NNReal.sqrt (6 + 2 / NNReal.sqrt 5 +
        4 * NNReal.sqrt (1 + 2 / NNReal.sqrt 5))))) := by
  refine ⟨centers_to_packing pirlCenter ?_ ?_⟩
  · intro i
    change ‖pirlCenter i‖ + 1 ≤ (least_fifteen_circle_packing_in_circle.answer : ℝ)
    rw [answer_coe_eq]
    suffices hsq : ‖pirlCenter i‖ ^ 2 ≤ r15 ^ 2 by
      nlinarith [norm_nonneg (pirlCenter i), r15_pos]
    unfold pirlCenter
    rw [mkVec_norm_sq]
    generalize (⟨i.val / 3, by omega⟩ : Fin 5) = k
    generalize (⟨i.val % 3, by omega⟩ : Fin 3) = j
    have hu := rot_unit k
    have hnorm : (rotCos k * baseX j - rotSin k * baseY j) ^ 2 +
        (rotSin k * baseX j + rotCos k * baseY j) ^ 2 = baseX j ^ 2 + baseY j ^ 2 := by
      linear_combination (baseX j ^ 2 + baseY j ^ 2) * hu
    rw [hnorm, r15_sq_eq_h5]
    fin_cases j <;> (simp [baseX, baseY]; try nlinarith [h5_pos])
  · intro i₁ i₂ hne
    suffices hsq : 4 ≤ ‖pirlCenter i₁ - pirlCenter i₂‖ ^ 2 by
      nlinarith [norm_nonneg (pirlCenter i₁ - pirlCenter i₂)]
    unfold pirlCenter
    set k₁ : Fin 5 := ⟨i₁.val / 3, by omega⟩
    set j₁ : Fin 3 := ⟨i₁.val % 3, by omega⟩
    set k₂ : Fin 5 := ⟨i₂.val / 3, by omega⟩
    set j₂ : Fin 3 := ⟨i₂.val % 3, by omega⟩
    rw [dist_sq_rot_eq k₁ k₂ j₁ j₂]
    apply dist_sq_base_ge_four (k₂ - k₁) j₁ j₂
    by_contra h
    push Not at h
    rcases h with ⟨hd, hj⟩
    have hk : k₁ = k₂ := eq_of_sub_eq_zero hd |>.symm
    have hv1 : i₁.val / 3 = i₂.val / 3 := congrArg Fin.val hk
    have hv2 : i₁.val % 3 = i₂.val % 3 := congrArg Fin.val hj
    exact hne (Fin.ext (by omega))

end Circles15
