import Mathlib.Analysis.InnerProductSpace.PiL2
import Solution.NearCube.EdgeMergeRigidity
import Solution.NearCube.HighMeanWidthJohn

open Set

/-- **Asymmetric Near-Cube Hadwiger Equality Case (Covering Form, `c(K) ≤ 7`)**. -/
theorem hadwiger_3d_near_cube_c7
    (K : Set (EuclideanSpace ℝ (Fin 3)))
    (hK_compact : IsCompact K)
    (hK_convex : Convex ℝ K)
    (hK_interior : (interior K).Nonempty)
    (hK_not_para : ¬ ∃ (A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3))
      (b : EuclideanSpace ℝ (Fin 3)),
      K = (fun x => A x + b) '' {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, |x i| ≤ 1})
    (A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3))
    (b : EuclideanSpace ℝ (Fin 3))
    (h_inner : (fun x : EuclideanSpace ℝ (Fin 3) => ((19 : ℝ) / 20) • x) ''
      {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, |x i| ≤ 1} ⊆
      (fun x => A x + b) '' K)
    (h_outer : (fun x => A x + b) '' K ⊆
      {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, |x i| ≤ 1}) :
    ∃ (r : ℝ), 0 < r ∧ r < 1 ∧
      ∃ (v : Fin 7 → EuclideanSpace ℝ (Fin 3)),
        K ⊆ ⋃ i : Fin 7, (fun x => r • x + v i) '' K :=
  Hadwiger3D.NearCube.near_cube_c7 ⟨hK_compact, hK_convex, hK_interior⟩ hK_not_para A b h_inner h_outer

/-- **Asymmetric Near-Cube Hadwiger Equality Case (Illumination Form, `7` directions)**. -/
theorem hadwiger_3d_near_cube_illumination
    (K : Set (EuclideanSpace ℝ (Fin 3)))
    (hK_compact : IsCompact K)
    (hK_convex : Convex ℝ K)
    (hK_interior : (interior K).Nonempty)
    (hK_not_para : ¬ ∃ (A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3))
      (b : EuclideanSpace ℝ (Fin 3)),
      K = (fun x => A x + b) '' {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, |x i| ≤ 1})
    (A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3))
    (b : EuclideanSpace ℝ (Fin 3))
    (h_inner : (fun x : EuclideanSpace ℝ (Fin 3) => ((19 : ℝ) / 20) • x) ''
      {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, |x i| ≤ 1} ⊆
      (fun x => A x + b) '' K)
    (h_outer : (fun x => A x + b) '' K ⊆
      {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, |x i| ≤ 1}) :
    ∃ (d : Fin 7 → EuclideanSpace ℝ (Fin 3)), (∀ i, d i ≠ 0) ∧
      ∀ x ∈ frontier K, ∃ i : Fin 7, ∃ t : ℝ, 0 < t ∧ x + t • d i ∈ interior K := by
  obtain ⟨d, hd_ne, hill⟩ :=
    Hadwiger3D.NearCube.near_cube_illumination ⟨hK_compact, hK_convex, hK_interior⟩ hK_not_para A b h_inner h_outer
  refine ⟨d, hd_ne, fun x hx => ?_⟩
  obtain ⟨i, _, t, ht, hxt⟩ := hill x hx
  exact ⟨i, t, ht, hxt⟩

/-- **Asymmetric Difference-Body Near-Cube Hadwiger Theorem (Covering Form, `c(K) ≤ 7`)**. -/
theorem hadwiger_3d_near_cube_diff_body_c7
    (K : Set (EuclideanSpace ℝ (Fin 3)))
    (hK_compact : IsCompact K)
    (hK_convex : Convex ℝ K)
    (hK_interior : (interior K).Nonempty)
    (hK_not_para : ¬ ∃ (A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3))
      (b : EuclideanSpace ℝ (Fin 3)),
      K = (fun x => A x + b) '' {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, |x i| ≤ 1})
    (A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3))
    (hS_inner : (fun x : EuclideanSpace ℝ (Fin 3) => ((39 : ℝ) / 40) • x) ''
      {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, |x i| ≤ 1} ⊆
      A '' {z : EuclideanSpace ℝ (Fin 3) | ∃ x ∈ K, ∃ y ∈ K, z = (1 / 2 : ℝ) • (x - y)})
    (hS_outer : A '' {z : EuclideanSpace ℝ (Fin 3) | ∃ x ∈ K, ∃ y ∈ K, z = (1 / 2 : ℝ) • (x - y)} ⊆
      {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, |x i| ≤ 1}) :
    ∃ (r : ℝ), 0 < r ∧ r < 1 ∧
      ∃ (v : Fin 7 → EuclideanSpace ℝ (Fin 3)),
        K ⊆ ⋃ i : Fin 7, (fun x => r • x + v i) '' K :=
  Hadwiger3D.NearCube.near_cube_diff_body_c7 ⟨hK_compact, hK_convex, hK_interior⟩ hK_not_para A hS_inner hS_outer

/-- **Asymmetric Difference-Body Near-Cube Hadwiger Theorem (Illumination Form, `7` directions)**. -/
theorem hadwiger_3d_near_cube_diff_body_illumination
    (K : Set (EuclideanSpace ℝ (Fin 3)))
    (hK_compact : IsCompact K)
    (hK_convex : Convex ℝ K)
    (hK_interior : (interior K).Nonempty)
    (hK_not_para : ¬ ∃ (A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3))
      (b : EuclideanSpace ℝ (Fin 3)),
      K = (fun x => A x + b) '' {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, |x i| ≤ 1})
    (A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3))
    (hS_inner : (fun x : EuclideanSpace ℝ (Fin 3) => ((39 : ℝ) / 40) • x) ''
      {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, |x i| ≤ 1} ⊆
      A '' {z : EuclideanSpace ℝ (Fin 3) | ∃ x ∈ K, ∃ y ∈ K, z = (1 / 2 : ℝ) • (x - y)})
    (hS_outer : A '' {z : EuclideanSpace ℝ (Fin 3) | ∃ x ∈ K, ∃ y ∈ K, z = (1 / 2 : ℝ) • (x - y)} ⊆
      {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, |x i| ≤ 1}) :
    ∃ (d : Fin 7 → EuclideanSpace ℝ (Fin 3)), (∀ i, d i ≠ 0) ∧
      ∀ x ∈ frontier K, ∃ i : Fin 7, ∃ t : ℝ, 0 < t ∧ x + t • d i ∈ interior K := by
  obtain ⟨d, hd_ne, hill⟩ :=
    Hadwiger3D.NearCube.near_cube_diff_body_illumination ⟨hK_compact, hK_convex, hK_interior⟩ hK_not_para A hS_inner hS_outer
  refine ⟨d, hd_ne, fun x hx => ?_⟩
  obtain ⟨i, _, t, ht, hxt⟩ := hill x hx
  exact ⟨i, t, ht, hxt⟩
