import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

open Set MeasureTheory
open scoped BigOperators

/-!
# 3D Strict Hadwiger Illumination (`c(K) ≤ 7` for Non-Parallelepipeds) — Standalone Challenge Statements

All six theorems below are stated using ONLY stock Mathlib definitions (zero custom definitions).
Theorems 1a–1b prove `c(K) ≤ 7` and 7-direction illumination under concentric near-cube containment
`(4/5) Q₃ ⊆ A(K) + b ⊆ Q₃` (improving the explicit radius from `19/20` to `4/5`).
Theorems 2a–2b prove `c(K) ≤ 7` and 7-direction illumination under difference-body near-cube
containment `(9/10) Q₃ ⊆ A(S) ⊆ Q₃` (improving `39/40` to `9/10`; this implies `c(K) ≤ 7` for
every non-parallelepiped with non-symmetric Banach–Mazur distance `d_BM(K, Q₃) ≤ 10/9`).
Theorems 3a–3b prove `c(K) ≤ 7` and 7-direction illumination in John's position for mean half-width
`I_S > (3/2)(1 - 10⁻⁸) = 3/2 - 3/(2·10⁸)` (improving `3/2 - 10⁻¹²`).
-/

/-- **Theorem 1a (Asymmetric Near-Cube Hadwiger Covering, `c(K) ≤ 7` for `(4/5) Q₃`)**:
Every non-parallelepiped compact convex body `K ⊂ ℝ³` with nonempty interior satisfying
`(4 / 5) • [-1, 1]³ ⊆ (fun x => A x + b) '' K ⊆ [-1, 1]³`
for some invertible continuous linear map `A` and translation `b` is covered by 7 smaller positive
homothetic copies of itself with a single uniform ratio `r ∈ (0, 1)`. -/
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
        K ⊆ ⋃ i : Fin 7, (fun x => r • x + v i) '' K := by
  sorry

/-- **Theorem 1b (Asymmetric Near-Cube Hadwiger Illumination, `7` directions for `(4/5) Q₃`)**:
Under the exact same hypotheses as `hadwiger_3d_near_cube_4_5_c7`, `∂K` is illuminated by 7 nonzero
directions. -/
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
  sorry

/-- **Theorem 2a (Difference-Body Near-Cube Covering, `c(K) ≤ 7` for `(9/10) Q₃`)**:
Every non-parallelepiped compact convex body `K ⊂ ℝ³` with nonempty interior whose halved difference
body `S = (1/2)(K - K)` satisfies `(9 / 10) • [-1, 1]³ ⊆ A '' S ⊆ [-1, 1]³` for some invertible
continuous linear map `A` is covered by 7 smaller positive homothetic copies of itself with a
single uniform ratio `r ∈ (0, 1)`. -/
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
        K ⊆ ⋃ i : Fin 7, (fun x => r • x + v i) '' K := by
  sorry

/-- **Theorem 2b (Difference-Body Near-Cube Illumination, `7` directions for `(9/10) Q₃`)**:
Under the exact same hypotheses as `hadwiger_3d_diff_body_9_10_c7`, `∂K` is illuminated by
7 nonzero directions. -/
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
  sorry

/-- **Theorem 3a (High Mean-Width John Rigidity, Covering Form `c(K) ≤ 7`)**:
Every non-parallelepiped compact convex body `K ⊂ ℝ³` whose halved difference body `S = (1/2)(K - K)`
is in John's position (`B³ ⊆ S` with isotropic contact decomposition `∑ c_s v_s ⊗ v_s = I₃`) and
satisfies `∫ u : S², h_S(u) dσ̃ > (3 / 2) * (1 - 1 / 10^8)` (i.e. `3 / 2 - 3 / (2 · 10^8)`) is
covered by 7 smaller positive homothetic copies of itself with a single uniform ratio `r ∈ (0, 1)`. -/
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
        K ⊆ ⋃ i : Fin 7, (fun x => ρ • x + w i) '' K := by
  sorry

/-- **Theorem 3b (High Mean-Width John Rigidity, Illumination Form `7` directions)**:
Under the exact same hypotheses as `hadwiger_3d_high_mean_width_sharp_c7`, `∂K` is illuminated by
7 nonzero directions. -/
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
  sorry
