/-
The definitions of `Circle`, `UnitCircle`, `Packing` and the statement of the two main theorems
are copied from `FormalConjectures/Wikipedia/SquarePacking.lean` in
https://github.com/google-deepmind/formal-conjectures (commit b1ab51f67039b7e5a8a2836ebc23b9bb90705369),
Copyright 2025 The Formal Conjectures Authors, licensed under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0). See NOTICE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Order.Bounds.Defs

/-!
# Core definitions and algebraic constants for 15 equal circles in a circle

This file contains:
1. The verbatim `SquarePacking` definitions (`Circle`, `UnitCircle`, `Packing`,
   `least_fifteen_circle_packing_in_circle.answer`) matching
   `FormalConjectures/Wikipedia/SquarePacking.lean`.
2. The exact equivalence between `Packing n UnitCircle (Circle r)` and center configurations
   in `ℝ²` (`packing_to_centers` and `centers_to_packing`).
3. The algebraic constants `h5`, `rho5`, `r15`, `D15`, `th0`, `Theta`, `psi` and their
   verified rational enclosures.
-/

open scoped NNReal

namespace EuclideanGeometry
scoped notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
end EuclideanGeometry

open EuclideanGeometry

namespace SquarePacking

/-- A circle of radius `r` (open disk) in `ℝ²`, matching `SquarePacking.lean`. -/
def Circle (r : ℝ≥0) : Set ℝ² :=
  {p : ℝ² | p 0 ^ 2 + p 1 ^ 2 < (r : ℝ) ^ 2}

/-- The unit circle (open unit disk) in `ℝ²`, matching `SquarePacking.lean`. -/
def UnitCircle : Set ℝ² := Circle 1

/-- A packing of `n` isometric copies of `s` inside `S`, matching `SquarePacking.lean`. -/
structure Packing (n : ℕ) (s : Set ℝ²) (S : Set ℝ²) where
  embeddings : Fin n → (ℝ² ≃ᵢ ℝ²)
  disjoint : Pairwise fun i j => Disjoint (embeddings i '' s) (embeddings j '' s)
  inside : ∀ i : Fin n, embeddings i '' s ⊆ S

/-- Exact optimal enclosing radius `R_15` for 15 unit circles in a circle. -/
noncomputable def least_fifteen_circle_packing_in_circle.answer : ℝ≥0 :=
  1 + NNReal.sqrt (6 + 2 / NNReal.sqrt 5 + 4 * NNReal.sqrt (1 + 2 / NNReal.sqrt 5))

end SquarePacking

namespace Circles15

open SquarePacking

/-! ### Exact equivalence between `Circle r` and `Metric.ball 0 r` -/

lemma norm_sq_eq_sum_sq (p : ℝ²) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

lemma mem_circle_iff (r : ℝ≥0) (p : ℝ²) : p ∈ Circle r ↔ ‖p‖ < (r : ℝ) := by
  change p 0 ^ 2 + p 1 ^ 2 < (r : ℝ) ^ 2 ↔ ‖p‖ < (r : ℝ)
  rw [← norm_sq_eq_sum_sq]
  constructor
  · intro h
    nlinarith [norm_nonneg p, r.coe_nonneg]
  · intro h
    nlinarith [norm_nonneg p, r.coe_nonneg]

lemma circle_eq_ball (r : ℝ≥0) : Circle r = Metric.ball (0 : ℝ²) (r : ℝ) := by
  ext p
  rw [mem_circle_iff, Metric.mem_ball, dist_zero_right]

lemma unitCircle_eq_ball : UnitCircle = Metric.ball (0 : ℝ²) 1 := by
  simpa [UnitCircle] using circle_eq_ball 1

/-- Construct a `Packing n UnitCircle (Circle r)` from center coordinates. -/
noncomputable def centers_to_packing {n : ℕ} {r : ℝ≥0} (c : Fin n → ℝ²)
    (h_rad : ∀ i, ‖c i‖ + 1 ≤ (r : ℝ))
    (h_sep : ∀ i j, i ≠ j → 2 ≤ ‖c i - c j‖) :
    Packing n UnitCircle (Circle r) where
  embeddings i := IsometryEquiv.vaddConst (c i)
  disjoint := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro p ⟨q₁, hq₁, hp₁⟩ ⟨q₂, hq₂, hp₂⟩
    rw [unitCircle_eq_ball, Metric.mem_ball, dist_zero_right] at hq₁ hq₂
    have hq : q₁ + c i = q₂ + c j := by
      have h1 : q₁ + c i = p := by simpa [IsometryEquiv.vaddConst, vadd_eq_add] using hp₁
      have h2 : q₂ + c j = p := by simpa [IsometryEquiv.vaddConst, vadd_eq_add] using hp₂
      exact h1.trans h2.symm
    have hdiff : c i - c j = q₂ - q₁ := by
      calc c i - c j = (q₁ + c i) - q₁ - c j := by abel
        _ = (q₂ + c j) - q₁ - c j := by rw [hq]
        _ = q₂ - q₁ := by abel
    have h2 : 2 ≤ ‖c i - c j‖ := h_sep i j hij
    have htri : ‖q₂ - q₁‖ ≤ ‖q₂‖ + ‖q₁‖ := norm_sub_le q₂ q₁
    rw [hdiff] at h2
    linarith
  inside := by
    intro i p ⟨q, hq, hp⟩
    rw [unitCircle_eq_ball, Metric.mem_ball, dist_zero_right] at hq
    rw [mem_circle_iff]
    have h1 : q + c i = p := by simpa [IsometryEquiv.vaddConst, vadd_eq_add] using hp
    rw [← h1]
    calc ‖q + c i‖ ≤ ‖q‖ + ‖c i‖ := norm_add_le q (c i)
      _ < 1 + ‖c i‖ := by linarith
      _ ≤ (r : ℝ) := by linarith [h_rad i]

/-- Extract centers from any `Packing n UnitCircle (Circle r)`. -/
lemma packing_to_centers {n : ℕ} {r : ℝ≥0} (P : Packing n UnitCircle (Circle r)) :
    let c : Fin n → ℝ² := fun i => P.embeddings i 0
    (∀ i, ‖c i‖ + 1 ≤ (r : ℝ)) ∧ (∀ i j, i ≠ j → 2 ≤ ‖c i - c j‖) := by
  intro c
  have himg : ∀ i, P.embeddings i '' UnitCircle = Metric.ball (c i) 1 := by
    intro i
    have h := (P.embeddings i).image_ball (0 : ℝ²) 1
    simpa only [← unitCircle_eq_ball] using h
  constructor
  · intro i
    by_contra hlt
    push Not at hlt
    have hsub : Metric.ball (c i) 1 ⊆ Metric.ball (0 : ℝ²) (r : ℝ) := by
      rw [← himg i, ← circle_eq_ball]
      exact P.inside i
    by_cases hc : c i = 0
    · have hr1 : (r : ℝ) < 1 := by simpa [hc] using hlt
      set t : ℝ := ((r : ℝ) + 1) / 2 with ht_def
      have ht0 : 0 < t := by rw [ht_def]; linarith [r.coe_nonneg]
      have ht1 : t < 1 := by rw [ht_def]; linarith
      have hrt : (r : ℝ) < t := by rw [ht_def]; linarith
      let v : ℝ² := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![t, 0]
      have hv_norm : ‖v‖ = t := by
        have hsq : ‖v‖ ^ 2 = t ^ 2 := by
          rw [norm_sq_eq_sum_sq]
          simp [v]
        nlinarith [norm_nonneg v]
      have hv_in : v ∈ Metric.ball (c i) 1 := by
        rw [hc, Metric.mem_ball, dist_zero_right, hv_norm]
        exact ht1
      have hv_out := hsub hv_in
      rw [Metric.mem_ball, dist_zero_right, hv_norm] at hv_out
      linarith
    · have hpos : 0 < ‖c i‖ := norm_pos_iff.mpr hc
      set t : ℝ := max (1 / 2) (((r : ℝ) - ‖c i‖ + 1) / 2) with ht_def
      have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      have ht1 : t < 1 := max_lt (by norm_num) (by linarith)
      have hrt : (r : ℝ) < ‖c i‖ + t := by
        have h1 : ((r : ℝ) - ‖c i‖ + 1) / 2 ≤ t := le_max_right _ _
        linarith
      let v : ℝ² := (1 + t / ‖c i‖) • c i
      have hv_dist : dist v (c i) = t := by
        rw [dist_eq_norm]
        have hsubv : v - c i = (t / ‖c i‖) • c i := by
          change (1 + t / ‖c i‖) • c i - c i = (t / ‖c i‖) • c i
          rw [add_smul, one_smul, add_sub_cancel_left]
        rw [hsubv, norm_smul, Real.norm_of_nonneg (div_nonneg ht0.le hpos.le),
            div_mul_cancel₀ t hpos.ne']
      have hv_in : v ∈ Metric.ball (c i) 1 := by
        rw [Metric.mem_ball, hv_dist]
        exact ht1
      have hv_out := hsub hv_in
      rw [Metric.mem_ball, dist_zero_right] at hv_out
      have hv_norm : ‖v‖ = ‖c i‖ + t := by
        change ‖(1 + t / ‖c i‖) • c i‖ = ‖c i‖ + t
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        field_simp [hpos.ne']
      linarith
  · intro i j hij
    by_contra hlt
    push Not at hlt
    let m : ℝ² := ((1 : ℝ) / 2) • (c i + c j)
    have hmi : dist m (c i) < 1 := by
      rw [dist_eq_norm]
      have h1 : m - c i = ((1 : ℝ) / 2) • (c j - c i) := by
        simp only [m, smul_add, smul_sub]
        module
      rw [h1, norm_smul, Real.norm_of_nonneg (by norm_num), norm_sub_rev]
      linarith
    have hmj : dist m (c j) < 1 := by
      rw [dist_eq_norm]
      have h1 : m - c j = ((1 : ℝ) / 2) • (c i - c j) := by
        simp only [m, smul_add, smul_sub]
        module
      rw [h1, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith
    have hdisj : Disjoint (Metric.ball (c i) 1) (Metric.ball (c j) 1) := by
      rw [← himg i, ← himg j]
      exact P.disjoint hij
    exact Set.disjoint_left.mp hdisj hmi hmj

/-! ### Algebraic constants for `N = 15` -/

noncomputable def h5 : ℝ := Real.sqrt (1 + 2 / Real.sqrt 5)
noncomputable def rho5 : ℝ := Real.sqrt (2 + 2 / Real.sqrt 5)
noncomputable def r15 : ℝ := Real.sqrt (6 + 2 / Real.sqrt 5 + 4 * Real.sqrt (1 + 2 / Real.sqrt 5))
noncomputable def D15 : ℝ := r15 - 4 / r15
noncomputable def th0 : ℝ := Real.arccos (1 - 2 / r15 ^ 2)

noncomputable def cosTheta (a b : ℝ) : ℝ := (a ^ 2 + b ^ 2 - 4) / (2 * a * b)
noncomputable def Theta (a b : ℝ) : ℝ := Real.arccos (max (-1) (min 1 (cosTheta a b)))
noncomputable def cosPsi (a : ℝ) : ℝ := (a ^ 2 + r15 ^ 2 - 4) / (2 * a * r15)
noncomputable def psi (a : ℝ) : ℝ := Real.arccos (max (-1) (min 1 (cosPsi a)))

lemma nnreal_sqrt_coe (x : ℝ≥0) : (NNReal.sqrt x : ℝ) = Real.sqrt (x : ℝ) := by
  have h1 : (NNReal.sqrt x : ℝ) ^ 2 = (x : ℝ) := by exact_mod_cast NNReal.sq_sqrt x
  have h2 : Real.sqrt (x : ℝ) ^ 2 = (x : ℝ) := Real.sq_sqrt x.coe_nonneg
  nlinarith [(NNReal.sqrt x).coe_nonneg, Real.sqrt_nonneg (x : ℝ)]

lemma answer_coe_eq :
    (least_fifteen_circle_packing_in_circle.answer : ℝ) = 1 + r15 := by
  unfold least_fifteen_circle_packing_in_circle.answer r15
  simp only [NNReal.coe_add, NNReal.coe_one, nnreal_sqrt_coe,
    NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat]

lemma sqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
lemma h5_sq : h5 ^ 2 = 1 + 2 / Real.sqrt 5 := Real.sq_sqrt (by positivity)
lemma h5_pos : 0 < h5 := Real.sqrt_pos.mpr (by positivity)
lemma rho5_sq : rho5 ^ 2 = 2 + 2 / Real.sqrt 5 := Real.sq_sqrt (by positivity)
lemma rho5_sq_eq_h5 : rho5 ^ 2 = 1 + h5 ^ 2 := by rw [rho5_sq, h5_sq]; ring
lemma rho5_pos : 0 < rho5 := Real.sqrt_pos.mpr (by positivity)
lemma r15_sq : r15 ^ 2 = 6 + 2 / Real.sqrt 5 + 4 * h5 := by
  unfold r15 h5
  exact Real.sq_sqrt (by positivity)
lemma r15_sq_eq_h5 : r15 ^ 2 = (h5 + 2) ^ 2 + 1 := by
  rw [r15_sq]; nlinarith [h5_sq]
lemma r15_pos : 0 < r15 := Real.sqrt_pos.mpr (by positivity)

/-! ### Verified 10-digit rational enclosures for `√5`, `h5`, `rho5`, `r15`, `D15` -/

lemma sqrt5_gt : (2236067977 : ℝ) / 1000000000 < Real.sqrt 5 := by
  have hsq : ((2236067977 : ℝ) / 1000000000) ^ 2 < 5 := by norm_num
  have h5s : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith [sqrt5_pos]

lemma sqrt5_lt : Real.sqrt 5 < (2236067978 : ℝ) / 1000000000 := by
  have hsq : (5 : ℝ) < ((2236067978 : ℝ) / 1000000000) ^ 2 := by norm_num
  have h5s : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith [sqrt5_pos]

lemma inv_sqrt5_gt : (2 : ℝ) / ((2236067978 : ℝ) / 1000000000) < 2 / Real.sqrt 5 := by
  exact div_lt_div_of_pos_left (by norm_num) sqrt5_pos sqrt5_lt

lemma inv_sqrt5_lt : 2 / Real.sqrt 5 < (2 : ℝ) / ((2236067977 : ℝ) / 1000000000) := by
  exact div_lt_div_of_pos_left (by norm_num) (by norm_num) sqrt5_gt

lemma h5_gt : (1376381920 : ℝ) / 1000000000 < h5 := by
  have h1 : ((1376381920 : ℝ) / 1000000000) ^ 2 < h5 ^ 2 := by
    rw [h5_sq]; linarith [inv_sqrt5_gt]
  nlinarith [h5_pos]

lemma h5_lt : h5 < (1376381921 : ℝ) / 1000000000 := by
  have h1 : h5 ^ 2 < ((1376381921 : ℝ) / 1000000000) ^ 2 := by
    rw [h5_sq]; linarith [inv_sqrt5_lt]
  nlinarith [h5_pos]

lemma rho5_gt : (1701301616 : ℝ) / 1000000000 < rho5 := by
  have h1 : ((1701301616 : ℝ) / 1000000000) ^ 2 < rho5 ^ 2 := by
    rw [rho5_sq]; linarith [inv_sqrt5_gt]
  nlinarith [rho5_pos]

lemma rho5_lt : rho5 < (1701301617 : ℝ) / 1000000000 := by
  have h1 : rho5 ^ 2 < ((1701301617 : ℝ) / 1000000000) ^ 2 := by
    rw [rho5_sq]; linarith [inv_sqrt5_lt]
  nlinarith [rho5_pos]

lemma r15_gt : (352135696 : ℝ) / 100000000 < r15 := by
  have h1 : ((352135696 : ℝ) / 100000000) ^ 2 < r15 ^ 2 := by
    rw [r15_sq]; linarith [inv_sqrt5_gt, h5_gt]
  nlinarith [r15_pos]

lemma r15_lt : r15 < (352135697 : ℝ) / 100000000 := by
  have h1 : r15 ^ 2 < ((352135697 : ℝ) / 100000000) ^ 2 := by
    rw [r15_sq]; linarith [inv_sqrt5_lt, h5_lt]
  nlinarith [r15_pos]

lemma D15_gt : (238543122 : ℝ) / 100000000 < D15 := by
  unfold D15
  have hinv : 4 / r15 < 4 / ((352135696 : ℝ) / 100000000) :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) r15_gt
  linarith [r15_gt]

lemma D15_lt : D15 < (238543124 : ℝ) / 100000000 := by
  unfold D15
  have hinv : 4 / ((352135697 : ℝ) / 100000000) < 4 / r15 :=
    div_lt_div_of_pos_left (by norm_num) r15_pos r15_lt
  linarith [r15_lt]

lemma D15_pos : 0 < D15 := by linarith [D15_gt]

lemma D15_lt_grid : D15 < (156332 : ℝ) / 65536 := by
  linarith [D15_lt]

lemma grid_d15_sq_lt : ((156332 : ℝ) / 65536) ^ 2 < r15 ^ 2 - 4 := by
  nlinarith [r15_gt]

lemma anal_lo_in_ball : rho5 - 1 / 32 < (109449 : ℝ) / 65536 := by
  linarith [rho5_lt]

lemma anal_hi_in_ball : (113544 : ℝ) / 65536 < rho5 + 1 / 32 := by
  linarith [rho5_gt]

end Circles15
