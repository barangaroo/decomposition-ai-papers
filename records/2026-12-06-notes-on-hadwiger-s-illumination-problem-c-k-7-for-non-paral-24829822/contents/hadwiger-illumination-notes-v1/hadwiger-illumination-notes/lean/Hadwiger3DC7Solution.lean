import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import SharpNearCube3D
import SharpHighMeanWidth3D

open Set MeasureTheory
open scoped BigOperators

/-!
# 3D Strict Hadwiger Illumination (`c(K) ≤ 7` for Non-Parallelepipeds) — Complete Verified Solution

Proves all six theorems of `Hadwiger3DC7Challenge.lean` with exact matching types, zero `sorry`,
and only the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

/-- **Theorem 1a (Asymmetric Near-Cube Hadwiger Covering, `c(K) ≤ 7` for `(4/5) Q₃`)**. -/
theorem hadwiger_3d_near_cube_4_5_c7
    (K : Set (EuclideanSpace ℝ (Fin 3)))
    (hK_compact : IsCompact K)
    (hK_convex : Convex ℝ K)
    (hK_interior : (interior K).Nonempty)
    (hK_not_para : ¬ ∃ (A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3))
      (b : EuclideanSpace ℝ (Fin 3)),
      K = (fun x => A x + b) '' {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, |x i| ≤ 1})
    (A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3))
    (b : EuclideanSpace ℝ (Fin 3))
    (h_inner : (fun x : EuclideanSpace ℝ (Fin 3) => ((4 : ℝ) / 5) • x) ''
      {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, |x i| ≤ 1} ⊆
      (fun x => A x + b) '' K)
    (h_outer : (fun x => A x + b) '' K ⊆
      {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, |x i| ≤ 1}) :
    ∃ (r : ℝ), 0 < r ∧ r < 1 ∧
      ∃ (v : Fin 7 → EuclideanSpace ℝ (Fin 3)),
        K ⊆ ⋃ i : Fin 7, (fun x => r • x + v i) '' K :=
  Hadwiger3D.SharpNearCube.near_cube_4_5_c7 ⟨hK_compact, hK_convex, hK_interior⟩ hK_not_para A b h_inner h_outer

/-- **Theorem 1b (Asymmetric Near-Cube Hadwiger Illumination, `7` directions for `(4/5) Q₃`)**. -/
theorem hadwiger_3d_near_cube_4_5_illumination
    (K : Set (EuclideanSpace ℝ (Fin 3)))
    (hK_compact : IsCompact K)
    (hK_convex : Convex ℝ K)
    (hK_interior : (interior K).Nonempty)
    (hK_not_para : ¬ ∃ (A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3))
      (b : EuclideanSpace ℝ (Fin 3)),
      K = (fun x => A x + b) '' {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, |x i| ≤ 1})
    (A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3))
    (b : EuclideanSpace ℝ (Fin 3))
    (h_inner : (fun x : EuclideanSpace ℝ (Fin 3) => ((4 : ℝ) / 5) • x) ''
      {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, |x i| ≤ 1} ⊆
      (fun x => A x + b) '' K)
    (h_outer : (fun x => A x + b) '' K ⊆
      {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, |x i| ≤ 1}) :
    ∃ (d : Fin 7 → EuclideanSpace ℝ (Fin 3)), (∀ i, d i ≠ 0) ∧
      ∀ x ∈ frontier K, ∃ i : Fin 7, ∃ t : ℝ, 0 < t ∧ x + t • d i ∈ interior K := by
  obtain ⟨d, hd_ne, hill⟩ :=
    Hadwiger3D.SharpNearCube.near_cube_4_5_illumination ⟨hK_compact, hK_convex, hK_interior⟩ hK_not_para A b h_inner h_outer
  refine ⟨d, hd_ne, fun x hx => ?_⟩
  obtain ⟨i, _, t, ht, hxt⟩ := hill x hx
  exact ⟨i, t, ht, hxt⟩

/-- **Theorem 2a (Difference-Body Near-Cube Covering, `c(K) ≤ 7` for `(9/10) Q₃`)**. -/
theorem hadwiger_3d_diff_body_9_10_c7
    (K : Set (EuclideanSpace ℝ (Fin 3)))
    (hK_compact : IsCompact K)
    (hK_convex : Convex ℝ K)
    (hK_interior : (interior K).Nonempty)
    (hK_not_para : ¬ ∃ (A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3))
      (b : EuclideanSpace ℝ (Fin 3)),
      K = (fun x => A x + b) '' {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, |x i| ≤ 1})
    (A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3))
    (hS_inner : (fun x : EuclideanSpace ℝ (Fin 3) => ((9 : ℝ) / 10) • x) ''
      {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, |x i| ≤ 1} ⊆
      A '' {z : EuclideanSpace ℝ (Fin 3) | ∃ x ∈ K, ∃ y ∈ K, z = (1 / 2 : ℝ) • (x - y)})
    (hS_outer : A '' {z : EuclideanSpace ℝ (Fin 3) | ∃ x ∈ K, ∃ y ∈ K, z = (1 / 2 : ℝ) • (x - y)} ⊆
      {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, |x i| ≤ 1}) :
    ∃ (r : ℝ), 0 < r ∧ r < 1 ∧
      ∃ (v : Fin 7 → EuclideanSpace ℝ (Fin 3)),
        K ⊆ ⋃ i : Fin 7, (fun x => r • x + v i) '' K :=
  Hadwiger3D.SharpNearCube.diff_body_9_10_c7 ⟨hK_compact, hK_convex, hK_interior⟩ hK_not_para A hS_inner hS_outer

/-- **Theorem 2b (Difference-Body Near-Cube Illumination, `7` directions for `(9/10) Q₃`)**. -/
theorem hadwiger_3d_diff_body_9_10_illumination
    (K : Set (EuclideanSpace ℝ (Fin 3)))
    (hK_compact : IsCompact K)
    (hK_convex : Convex ℝ K)
    (hK_interior : (interior K).Nonempty)
    (hK_not_para : ¬ ∃ (A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3))
      (b : EuclideanSpace ℝ (Fin 3)),
      K = (fun x => A x + b) '' {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, |x i| ≤ 1})
    (A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3))
    (hS_inner : (fun x : EuclideanSpace ℝ (Fin 3) => ((9 : ℝ) / 10) • x) ''
      {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, |x i| ≤ 1} ⊆
      A '' {z : EuclideanSpace ℝ (Fin 3) | ∃ x ∈ K, ∃ y ∈ K, z = (1 / 2 : ℝ) • (x - y)})
    (hS_outer : A '' {z : EuclideanSpace ℝ (Fin 3) | ∃ x ∈ K, ∃ y ∈ K, z = (1 / 2 : ℝ) • (x - y)} ⊆
      {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, |x i| ≤ 1}) :
    ∃ (d : Fin 7 → EuclideanSpace ℝ (Fin 3)), (∀ i, d i ≠ 0) ∧
      ∀ x ∈ frontier K, ∃ i : Fin 7, ∃ t : ℝ, 0 < t ∧ x + t • d i ∈ interior K := by
  obtain ⟨d, hd_ne, hill⟩ :=
    Hadwiger3D.SharpNearCube.diff_body_9_10_illumination ⟨hK_compact, hK_convex, hK_interior⟩ hK_not_para A hS_inner hS_outer
  refine ⟨d, hd_ne, fun x hx => ?_⟩
  obtain ⟨i, _, t, ht, hxt⟩ := hill x hx
  exact ⟨i, t, ht, hxt⟩

/-- **Theorem 3a (High Mean-Width John Rigidity, Covering Form `c(K) ≤ 7`)**. -/
theorem hadwiger_3d_high_mean_width_sharp_c7
    (K : Set (EuclideanSpace ℝ (Fin 3)))
    (hK_compact : IsCompact K)
    (hK_convex : Convex ℝ K)
    (hK_interior : (interior K).Nonempty)
    (hK_not_para : ¬ ∃ (A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3))
      (b : EuclideanSpace ℝ (Fin 3)),
      K = (fun x => A x + b) '' {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, |x i| ≤ 1})
    (hB : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊆
      {z : EuclideanSpace ℝ (Fin 3) | ∃ x ∈ K, ∃ y ∈ K, z = (1 / 2 : ℝ) • (x - y)})
    {r : ℕ} {v : Fin r → EuclideanSpace ℝ (Fin 3)} {c : Fin r → ℝ}
    (hr : 3 ≤ r)
    (hv_norm : ∀ s : Fin r, ‖v s‖ = 1)
    (hc_pos : ∀ s : Fin r, 0 < c s)
    (hc_sum : ∑ s : Fin r, c s = 3)
    (hdecomp : ∀ x y : EuclideanSpace ℝ (Fin 3),
      inner ℝ x y = ∑ s : Fin r, c s * inner ℝ (v s) x * inner ℝ (v s) y)
    (hsupport : ∀ s : Fin r,
      ∀ x ∈ {z : EuclideanSpace ℝ (Fin 3) | ∃ a ∈ K, ∃ b ∈ K, z = (1 / 2 : ℝ) • (a - b)},
        |inner ℝ (v s) x| ≤ 1)
    (hmean_gt : (3 : ℝ) / 2 - (3 : ℝ) / (2 * (10 : ℝ) ^ 8) <
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        sSup ((fun x : EuclideanSpace ℝ (Fin 3) => inner ℝ x u.1) ''
          {z : EuclideanSpace ℝ (Fin 3) | ∃ a ∈ K, ∃ b ∈ K, z = (1 / 2 : ℝ) • (a - b)})
        ∂(((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere Set.univ)⁻¹ •
          (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere)) :
    ∃ (ρ : ℝ), 0 < ρ ∧ ρ < 1 ∧
      ∃ (w : Fin 7 → EuclideanSpace ℝ (Fin 3)),
        K ⊆ ⋃ i : Fin 7, (fun x => ρ • x + w i) '' K :=
  Hadwiger3D.SharpNearCube.high_mean_width_sharp_c7 ⟨hK_compact, hK_convex, hK_interior⟩
    hK_not_para hB hr hv_norm hc_pos hc_sum hdecomp hsupport hmean_gt

/-- **Theorem 3b (High Mean-Width John Rigidity, Illumination Form `7` directions)**. -/
theorem hadwiger_3d_high_mean_width_sharp_illumination
    (K : Set (EuclideanSpace ℝ (Fin 3)))
    (hK_compact : IsCompact K)
    (hK_convex : Convex ℝ K)
    (hK_interior : (interior K).Nonempty)
    (hK_not_para : ¬ ∃ (A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3))
      (b : EuclideanSpace ℝ (Fin 3)),
      K = (fun x => A x + b) '' {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, |x i| ≤ 1})
    (hB : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊆
      {z : EuclideanSpace ℝ (Fin 3) | ∃ x ∈ K, ∃ y ∈ K, z = (1 / 2 : ℝ) • (x - y)})
    {r : ℕ} {v : Fin r → EuclideanSpace ℝ (Fin 3)} {c : Fin r → ℝ}
    (hr : 3 ≤ r)
    (hv_norm : ∀ s : Fin r, ‖v s‖ = 1)
    (hc_pos : ∀ s : Fin r, 0 < c s)
    (hc_sum : ∑ s : Fin r, c s = 3)
    (hdecomp : ∀ x y : EuclideanSpace ℝ (Fin 3),
      inner ℝ x y = ∑ s : Fin r, c s * inner ℝ (v s) x * inner ℝ (v s) y)
    (hsupport : ∀ s : Fin r,
      ∀ x ∈ {z : EuclideanSpace ℝ (Fin 3) | ∃ a ∈ K, ∃ b ∈ K, z = (1 / 2 : ℝ) • (a - b)},
        |inner ℝ (v s) x| ≤ 1)
    (hmean_gt : (3 : ℝ) / 2 - (3 : ℝ) / (2 * (10 : ℝ) ^ 8) <
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        sSup ((fun x : EuclideanSpace ℝ (Fin 3) => inner ℝ x u.1) ''
          {z : EuclideanSpace ℝ (Fin 3) | ∃ a ∈ K, ∃ b ∈ K, z = (1 / 2 : ℝ) • (a - b)})
        ∂(((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere Set.univ)⁻¹ •
          (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere)) :
    ∃ (d : Fin 7 → EuclideanSpace ℝ (Fin 3)), (∀ i, d i ≠ 0) ∧
      ∀ x ∈ frontier K, ∃ i : Fin 7, ∃ t : ℝ, 0 < t ∧ x + t • d i ∈ interior K := by
  obtain ⟨d, hd_ne, hill⟩ :=
    Hadwiger3D.SharpNearCube.high_mean_width_sharp_illumination ⟨hK_compact, hK_convex, hK_interior⟩
      hK_not_para hB hr hv_norm hc_pos hc_sum hdecomp hsupport hmean_gt
  refine ⟨d, hd_ne, fun x hx => ?_⟩
  obtain ⟨i, _, t, ht, hxt⟩ := hill x hx
  exact ⟨i, t, ht, hxt⟩

#print axioms hadwiger_3d_near_cube_4_5_c7
#print axioms hadwiger_3d_near_cube_4_5_illumination
#print axioms hadwiger_3d_diff_body_9_10_c7
#print axioms hadwiger_3d_diff_body_9_10_illumination
#print axioms hadwiger_3d_high_mean_width_sharp_c7
#print axioms hadwiger_3d_high_mean_width_sharp_illumination
