import Mathlib.Analysis.InnerProductSpace.PiL2

open Set

/-- **All-Dimension Quantitative Near-Cube Hadwiger Equality Case (Covering Form, `c(K) ≤ 2^n - 1`)**:
For every dimension `n ≥ 2` and every non-parallelotope compact convex body `K ⊂ ℝⁿ` with nonempty
interior satisfying `(1 - 1 / (8n)) • [-1, 1]ⁿ ⊆ (fun x => A x + b) '' K ⊆ [-1, 1]ⁿ` for some
invertible continuous linear map `A` and translation `b`, `K` is covered by `2^n - 1` smaller
positive homothetic copies of itself with a single uniform ratio `r ∈ (0, 1)`. -/
theorem hadwiger_nd_near_cube_covering
    (n : ℕ) (hn : 2 ≤ n)
    (K : Set (EuclideanSpace ℝ (Fin n)))
    (hK_compact : IsCompact K)
    (hK_convex : Convex ℝ K)
    (hK_interior : (interior K).Nonempty)
    (hK_not_para : ¬ ∃ (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
      (b : EuclideanSpace ℝ (Fin n)),
      K = (fun x => A x + b) '' {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, |x i| ≤ 1})
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n))
    (h_inner : (fun x : EuclideanSpace ℝ (Fin n) => (1 - (1 : ℝ) / (8 * (n : ℝ))) • x) ''
      {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, |x i| ≤ 1} ⊆
      (fun x => A x + b) '' K)
    (h_outer : (fun x => A x + b) '' K ⊆
      {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, |x i| ≤ 1}) :
    ∃ (r : ℝ), 0 < r ∧ r < 1 ∧
      ∃ (v : Fin (2 ^ n - 1) → EuclideanSpace ℝ (Fin n)),
        K ⊆ ⋃ i : Fin (2 ^ n - 1), (fun x => r • x + v i) '' K := by
  sorry

/-- **All-Dimension Quantitative Near-Cube Hadwiger Equality Case (Illumination Form, `2^n - 1`)**:
Under the exact same hypotheses as `hadwiger_nd_near_cube_covering`, `∂K` is illuminated by
`2^n - 1` nonzero directions. -/
theorem hadwiger_nd_near_cube_illumination
    (n : ℕ) (hn : 2 ≤ n)
    (K : Set (EuclideanSpace ℝ (Fin n)))
    (hK_compact : IsCompact K)
    (hK_convex : Convex ℝ K)
    (hK_interior : (interior K).Nonempty)
    (hK_not_para : ¬ ∃ (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
      (b : EuclideanSpace ℝ (Fin n)),
      K = (fun x => A x + b) '' {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, |x i| ≤ 1})
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n))
    (h_inner : (fun x : EuclideanSpace ℝ (Fin n) => (1 - (1 : ℝ) / (8 * (n : ℝ))) • x) ''
      {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, |x i| ≤ 1} ⊆
      (fun x => A x + b) '' K)
    (h_outer : (fun x => A x + b) '' K ⊆
      {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, |x i| ≤ 1}) :
    ∃ (d : Fin (2 ^ n - 1) → EuclideanSpace ℝ (Fin n)), (∀ i, d i ≠ 0) ∧
      ∀ x ∈ frontier K, ∃ i : Fin (2 ^ n - 1), ∃ t : ℝ, 0 < t ∧ x + t • d i ∈ interior K := by
  sorry

/-- **All-Dimension Difference-Body Near-Cube Hadwiger Theorem (Covering Form, `c(K) ≤ 2^n - 1`)**:
For every dimension `n ≥ 2` and every non-parallelotope compact convex body `K ⊂ ℝⁿ` with nonempty
interior whose halved difference body `S = (1/2)(K - K)` satisfies
`(1 - 1 / (16n)) • [-1, 1]ⁿ ⊆ A '' S ⊆ [-1, 1]ⁿ` for some invertible continuous linear map `A`,
`K` is covered by `2^n - 1` smaller positive homothetic copies of itself with a single uniform
ratio `r ∈ (0, 1)`. -/
theorem hadwiger_nd_near_cube_diff_body_covering
    (n : ℕ) (hn : 2 ≤ n)
    (K : Set (EuclideanSpace ℝ (Fin n)))
    (hK_compact : IsCompact K)
    (hK_convex : Convex ℝ K)
    (hK_interior : (interior K).Nonempty)
    (hK_not_para : ¬ ∃ (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
      (b : EuclideanSpace ℝ (Fin n)),
      K = (fun x => A x + b) '' {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, |x i| ≤ 1})
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hS_inner : (fun x : EuclideanSpace ℝ (Fin n) => (1 - (1 : ℝ) / (16 * (n : ℝ))) • x) ''
      {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, |x i| ≤ 1} ⊆
      A '' {z : EuclideanSpace ℝ (Fin n) | ∃ x ∈ K, ∃ y ∈ K, z = (1 / 2 : ℝ) • (x - y)})
    (hS_outer : A '' {z : EuclideanSpace ℝ (Fin n) | ∃ x ∈ K, ∃ y ∈ K, z = (1 / 2 : ℝ) • (x - y)} ⊆
      {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, |x i| ≤ 1}) :
    ∃ (r : ℝ), 0 < r ∧ r < 1 ∧
      ∃ (v : Fin (2 ^ n - 1) → EuclideanSpace ℝ (Fin n)),
        K ⊆ ⋃ i : Fin (2 ^ n - 1), (fun x => r • x + v i) '' K := by
  sorry

/-- **All-Dimension Difference-Body Near-Cube Hadwiger Theorem (Illumination Form, `2^n - 1`)**:
Under the exact same hypotheses as `hadwiger_nd_near_cube_diff_body_covering`, `∂K` is illuminated
by `2^n - 1` nonzero directions. -/
theorem hadwiger_nd_near_cube_diff_body_illumination
    (n : ℕ) (hn : 2 ≤ n)
    (K : Set (EuclideanSpace ℝ (Fin n)))
    (hK_compact : IsCompact K)
    (hK_convex : Convex ℝ K)
    (hK_interior : (interior K).Nonempty)
    (hK_not_para : ¬ ∃ (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
      (b : EuclideanSpace ℝ (Fin n)),
      K = (fun x => A x + b) '' {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, |x i| ≤ 1})
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hS_inner : (fun x : EuclideanSpace ℝ (Fin n) => (1 - (1 : ℝ) / (16 * (n : ℝ))) • x) ''
      {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, |x i| ≤ 1} ⊆
      A '' {z : EuclideanSpace ℝ (Fin n) | ∃ x ∈ K, ∃ y ∈ K, z = (1 / 2 : ℝ) • (x - y)})
    (hS_outer : A '' {z : EuclideanSpace ℝ (Fin n) | ∃ x ∈ K, ∃ y ∈ K, z = (1 / 2 : ℝ) • (x - y)} ⊆
      {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, |x i| ≤ 1}) :
    ∃ (d : Fin (2 ^ n - 1) → EuclideanSpace ℝ (Fin n)), (∀ i, d i ≠ 0) ∧
      ∀ x ∈ frontier K, ∃ i : Fin (2 ^ n - 1), ∃ t : ℝ, 0 < t ∧ x + t • d i ∈ interior K := by
  sorry
