import Solution.Nd.NearCubeNd

open Set

/-- **All-Dimension Quantitative Near-Cube Hadwiger Equality Case (Covering Form, `c(K) ≤ 2^n - 1`)**:
Exact zero-custom-definition specification matching `NearCubeNdChallenge.lean`. -/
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
        K ⊆ ⋃ i : Fin (2 ^ n - 1), (fun x => r • x + v i) '' K :=
  HadwigerNd.NearCube.near_cube_covering hn ⟨hK_compact, hK_convex, hK_interior⟩
    hK_not_para A b h_inner h_outer

/-- **All-Dimension Quantitative Near-Cube Hadwiger Equality Case (Illumination Form, `2^n - 1`)**:
Exact zero-custom-definition specification matching `NearCubeNdChallenge.lean`. -/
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
      ∀ x ∈ frontier K, ∃ i : Fin (2 ^ n - 1), ∃ t : ℝ, 0 < t ∧ x + t • d i ∈ interior K :=
  let ⟨d, hd, hill⟩ := HadwigerNd.NearCube.near_cube_illumination hn
    ⟨hK_compact, hK_convex, hK_interior⟩ hK_not_para A b h_inner h_outer
  ⟨d, hd, fun x hx =>
    let ⟨i, _, t, ht, hxt⟩ := hill x hx
    ⟨i, t, ht, hxt⟩⟩

/-- **All-Dimension Difference-Body Near-Cube Hadwiger Theorem (Covering Form, `c(K) ≤ 2^n - 1`)**:
Exact zero-custom-definition specification matching `NearCubeNdChallenge.lean`. -/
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
        K ⊆ ⋃ i : Fin (2 ^ n - 1), (fun x => r • x + v i) '' K :=
  HadwigerNd.NearCube.near_cube_diff_body_covering hn ⟨hK_compact, hK_convex, hK_interior⟩
    hK_not_para A hS_inner hS_outer

/-- **All-Dimension Difference-Body Near-Cube Hadwiger Theorem (Illumination Form, `2^n - 1`)**:
Exact zero-custom-definition specification matching `NearCubeNdChallenge.lean`. -/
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
      ∀ x ∈ frontier K, ∃ i : Fin (2 ^ n - 1), ∃ t : ℝ, 0 < t ∧ x + t • d i ∈ interior K :=
  let ⟨d, hd, hill⟩ := HadwigerNd.NearCube.near_cube_diff_body_illumination hn
    ⟨hK_compact, hK_convex, hK_interior⟩ hK_not_para A hS_inner hS_outer
  ⟨d, hd, fun x hx =>
    let ⟨i, _, t, ht, hxt⟩ := hill x hx
    ⟨i, t, ht, hxt⟩⟩
