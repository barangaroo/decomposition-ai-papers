import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.InnerProductSpace.PiL2
import Solution.Asym7.ReachAndPolytope10
import Solution.Asym7.PlanarAndLowWidth
import Solution.Asym7.StructuralRigidity

open Set

/-- **Asymmetric Hadwiger Equality Case for All 3-Polytopes with at Most 10 Vertices (Covering Form)**:
Every non-parallelepiped convex polytope `K = conv(V) ⊂ ℝ³` with nonempty interior and at most 10
generating vertices (`V.card ≤ 10`, covering by Euler's formula all non-parallelepiped 3-polytopes
with at most 7 facets — including all 6-facet combinatorial cubes and all 1-shaved cubes attaining
the sharp value `c(K) = 7`) is covered by 7 smaller positive homothetic copies of itself with a
single uniform ratio `r ∈ (0, 1)`. -/
theorem hadwiger_3d_polytope_le_10_vertices_c7
    (V : Finset (EuclideanSpace ℝ (Fin 3)))
    (hV_card : V.card ≤ 10)
    (hK_interior : (interior (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 3))))).Nonempty)
    (hK_not_para : ¬ ∃ (A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3))
      (b : EuclideanSpace ℝ (Fin 3)),
      convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 3))) =
        (fun x => A x + b) '' {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, |x i| ≤ 1}) :
    ∃ (r : ℝ), 0 < r ∧ r < 1 ∧
      ∃ (v : Fin 7 → EuclideanSpace ℝ (Fin 3)),
        convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 3))) ⊆
          ⋃ i : Fin 7,
            (fun x => r • x + v i) '' convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 3))) :=
  Hadwiger3D.Asym7.polytope_le_10_vertices_c7 V hV_card hK_interior hK_not_para

/-- **Asymmetric Hadwiger Equality Case for All 3-Polytopes with at Most 10 Vertices (Illumination Form)**:
Every non-parallelepiped convex polytope `K = conv(V) ⊂ ℝ³` with nonempty interior and `V.card ≤ 10`
is illuminated by 7 nonzero directions. -/
theorem hadwiger_3d_polytope_le_10_vertices_illumination
    (V : Finset (EuclideanSpace ℝ (Fin 3)))
    (hV_card : V.card ≤ 10)
    (hK_interior : (interior (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 3))))).Nonempty)
    (hK_not_para : ¬ ∃ (A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3))
      (b : EuclideanSpace ℝ (Fin 3)),
      convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 3))) =
        (fun x => A x + b) '' {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, |x i| ≤ 1}) :
    ∃ (d : Fin 7 → EuclideanSpace ℝ (Fin 3)), (∀ i, d i ≠ 0) ∧
      ∀ x ∈ frontier (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 3)))),
        ∃ i : Fin 7, ∃ t : ℝ, 0 < t ∧
          x + t • d i ∈ interior (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 3)))) := by
  obtain ⟨d, hd_ne, hill⟩ :=
    Hadwiger3D.Asym7.polytope_le_10_vertices_illumination V hV_card hK_interior hK_not_para
  refine ⟨d, hd_ne, fun x hx => ?_⟩
  obtain ⟨i, _, t, ht, hxt⟩ := hill x hx
  exact ⟨i, t, ht, hxt⟩

/-- **Asymmetric Planar-Shadow Illumination Theorem (Covering Form, `c(K) ≤ 6`)**:
Every compact convex body `K ⊂ ℝ³` with nonempty interior admitting a segment-free unit direction
`w` whose shadow boundary lies in an affine plane `{x | ⟨n, x⟩ = c}` (including asymmetric one-sided
bodies such as pyramids, cones, and frustums) is covered by 6 smaller positive homothetic copies of
itself with a single uniform ratio `r ∈ (0, 1)`. -/
theorem hadwiger_3d_planar_shadow_c6
    (K : Set (EuclideanSpace ℝ (Fin 3)))
    (hK_compact : IsCompact K)
    (hK_convex : Convex ℝ K)
    (hK_interior : (interior K).Nonempty)
    (w : EuclideanSpace ℝ (Fin 3))
    (hw_norm : ‖w‖ = 1)
    (hw_segfree : ∀ a ∈ frontier K, ∀ b ∈ frontier K, a ≠ b → segment ℝ a b ⊆ frontier K →
      ¬ ∃ t : ℝ, b - a = t • w)
    (n : EuclideanSpace ℝ (Fin 3)) (hn : n ≠ 0) (c : ℝ)
    (hplanar : ∀ x ∈ frontier K,
      (¬ ∃ t : ℝ, 0 < t ∧ x + t • w ∈ interior K) →
      (¬ ∃ t : ℝ, 0 < t ∧ x + t • (-w) ∈ interior K) →
      inner ℝ n x = c) :
    ∃ (r : ℝ), 0 < r ∧ r < 1 ∧
      ∃ (v : Fin 6 → EuclideanSpace ℝ (Fin 3)),
        K ⊆ ⋃ i : Fin 6, (fun x => r • x + v i) '' K := by
  let wS : Hadwiger3D.S2 := ⟨w, mem_sphere_zero_iff_norm.mpr hw_norm⟩
  have hw_ne : w ≠ 0 := fun h => by rw [h, norm_zero] at hw_norm; norm_num at hw_norm
  exact Hadwiger3D.Asym7.planar_shadow_six_homothets
    ⟨hK_compact, hK_convex, hK_interior⟩ (w := wS) hw_segfree hn
    (fun x hx h1 h2 => hplanar x hx (fun ⟨t, ht, hxt⟩ => h1 ⟨hw_ne, t, ht, hxt⟩)
      (fun ⟨t, ht, hxt⟩ => h2 ⟨neg_ne_zero.mpr hw_ne, t, ht, hxt⟩))

/-- **Asymmetric Planar-Shadow Illumination Theorem (Illumination Form, `c(K) ≤ 6`)**:
Every compact convex body `K ⊂ ℝ³` with nonempty interior admitting a segment-free unit direction
`w` whose shadow boundary lies in an affine plane is illuminated by 6 nonzero directions. -/
theorem hadwiger_3d_planar_shadow_illumination
    (K : Set (EuclideanSpace ℝ (Fin 3)))
    (hK_compact : IsCompact K)
    (hK_convex : Convex ℝ K)
    (hK_interior : (interior K).Nonempty)
    (w : EuclideanSpace ℝ (Fin 3))
    (hw_norm : ‖w‖ = 1)
    (hw_segfree : ∀ a ∈ frontier K, ∀ b ∈ frontier K, a ≠ b → segment ℝ a b ⊆ frontier K →
      ¬ ∃ t : ℝ, b - a = t • w)
    (n : EuclideanSpace ℝ (Fin 3)) (hn : n ≠ 0) (c : ℝ)
    (hplanar : ∀ x ∈ frontier K,
      (¬ ∃ t : ℝ, 0 < t ∧ x + t • w ∈ interior K) →
      (¬ ∃ t : ℝ, 0 < t ∧ x + t • (-w) ∈ interior K) →
      inner ℝ n x = c) :
    ∃ (d : Fin 6 → EuclideanSpace ℝ (Fin 3)), (∀ i, d i ≠ 0) ∧
      ∀ x ∈ frontier K, ∃ i : Fin 6, ∃ t : ℝ, 0 < t ∧ x + t • d i ∈ interior K := by
  let wS : Hadwiger3D.S2 := ⟨w, mem_sphere_zero_iff_norm.mpr hw_norm⟩
  have hw_ne : w ≠ 0 := fun h => by rw [h, norm_zero] at hw_norm; norm_num at hw_norm
  obtain ⟨d, hd_ne, hill⟩ := Hadwiger3D.Asym7.planar_shadow_six_dirs_illumination
    ⟨hK_compact, hK_convex, hK_interior⟩ (w := wS) hw_segfree hn
    (fun x hx h1 h2 => hplanar x hx (fun ⟨t, ht, hxt⟩ => h1 ⟨hw_ne, t, ht, hxt⟩)
      (fun ⟨t, ht, hxt⟩ => h2 ⟨neg_ne_zero.mpr hw_ne, t, ht, hxt⟩))
  refine ⟨d, hd_ne, fun x hx => ?_⟩
  obtain ⟨i, _, t, ht, hxt⟩ := hill x hx
  exact ⟨i, t, ht, hxt⟩
