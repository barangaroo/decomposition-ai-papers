import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

open Set

/-- **Three opposite pairs of smaller homothets (origin-symmetric form)**:
Every origin-symmetric (`K = -K`) compact convex subset `K ⊂ ℝ³` with nonempty interior
that is not a parallelepiped is covered by 3 symmetric pairs of smaller positive
homothetic copies `(r • K + v i) ∪ (r • K - v i)` with a single uniform ratio `r ∈ (0, 1)`. -/
theorem chk.lassak_1984_origin_symmetric_3d
    (K : Set (EuclideanSpace ℝ (Fin 3)))
    (hK_compact : IsCompact K)
    (hK_convex : Convex ℝ K)
    (hK_interior : (interior K).Nonempty)
    (hK_symm : ∀ x, x ∈ K ↔ -x ∈ K)
    (hK_not_para : ¬ ∃ (A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3))
      (b : EuclideanSpace ℝ (Fin 3)),
      K = (fun x => A x + b) '' {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, |x i| ≤ 1}) :
    ∃ (r : ℝ), 0 < r ∧ r < 1 ∧
      ∃ (v : Fin 3 → EuclideanSpace ℝ (Fin 3)),
        K ⊆ ⋃ i : Fin 3, ((fun x => r • x + v i) '' K ∪ (fun x => r • x - v i) '' K) := by
  sorry

/-- **Six smaller homothets for centrally symmetric non-parallelepipeds in ℝ³
(arbitrary center)**:
Every centrally symmetric compact convex subset `K ⊂ ℝ³` with nonempty interior that is
not a parallelepiped can be covered by 6 smaller positive homothetic copies of itself
with a single uniform ratio `r ∈ (0, 1)`. -/
theorem chk.lassak_1984_centrally_symmetric_3d
    (K : Set (EuclideanSpace ℝ (Fin 3)))
    (hK_compact : IsCompact K)
    (hK_convex : Convex ℝ K)
    (hK_interior : (interior K).Nonempty)
    (c : EuclideanSpace ℝ (Fin 3))
    (hK_symm : ∀ x, c + x ∈ K ↔ c - x ∈ K)
    (hK_not_para : ¬ ∃ (A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3))
      (b : EuclideanSpace ℝ (Fin 3)),
      K = (fun x => A x + b) '' {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, |x i| ≤ 1}) :
    ∃ (r : ℝ), 0 < r ∧ r < 1 ∧
      ∃ (v : Fin 6 → EuclideanSpace ℝ (Fin 3)),
        K ⊆ ⋃ i : Fin 6, (fun x => r • x + v i) '' K := by
  sorry

/-- **Three pairs of opposite directions (illumination form)**:
Every centrally symmetric compact convex subset `K ⊂ ℝ³` with nonempty interior that is
not a parallelepiped is illuminated by 3 pairs of opposite nonzero directions `{±d₁, ±d₂, ±d₃}`. -/
theorem chk.lassak_1984_three_opposite_pairs_illumination
    (K : Set (EuclideanSpace ℝ (Fin 3)))
    (hK_compact : IsCompact K)
    (hK_convex : Convex ℝ K)
    (hK_interior : (interior K).Nonempty)
    (c : EuclideanSpace ℝ (Fin 3))
    (hK_symm : ∀ x, c + x ∈ K ↔ c - x ∈ K)
    (hK_not_para : ¬ ∃ (A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3))
      (b : EuclideanSpace ℝ (Fin 3)),
      K = (fun x => A x + b) '' {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, |x i| ≤ 1}) :
    ∃ (d : Fin 3 → EuclideanSpace ℝ (Fin 3)), (∀ i, d i ≠ 0) ∧
      ∀ x ∈ frontier K, ∃ i : Fin 3,
        (∃ t : ℝ, 0 < t ∧ x + t • d i ∈ interior K) ∨
        (∃ t : ℝ, 0 < t ∧ x + t • (-d i) ∈ interior K) := by
  sorry

/-- **Matching Lower Bound (`c_±(K) ≥ 6`)**:
No compact convex subset `K ⊂ ℝ³` with nonempty interior is illuminated by 2 pairs of
opposite directions `{±u₁, ±u₂}`. Combined with `lassak_1984_three_opposite_pairs_illumination`,
this determines `c_±(K) = 6` for every non-parallelepiped centrally symmetric convex body in `ℝ³`. -/
theorem chk.lassak_1984_two_opposite_pairs_insufficient
    (K : Set (EuclideanSpace ℝ (Fin 3)))
    (hK_compact : IsCompact K)
    (hK_convex : Convex ℝ K)
    (hK_interior : (interior K).Nonempty)
    (u₁ u₂ : EuclideanSpace ℝ (Fin 3)) :
    ∃ x ∈ frontier K,
      (¬ ∃ t : ℝ, 0 < t ∧ x + t • u₁ ∈ interior K) ∧
      (¬ ∃ t : ℝ, 0 < t ∧ x + t • (-u₁) ∈ interior K) ∧
      (¬ ∃ t : ℝ, 0 < t ∧ x + t • u₂ ∈ interior K) ∧
      (¬ ∃ t : ℝ, 0 < t ∧ x + t • (-u₂) ∈ interior K) := by
  sorry
