import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Solution.Endgame

open Set

/-- **Hadwiger's covering conjecture in three dimensions (Theorem 1.1)**:
Every compact convex subset `K ⊂ ℝ³` with nonempty interior can be covered by
eight smaller positive homothetic copies of itself, with a single uniform ratio
`r ∈ (0, 1)`. -/
theorem hadwiger_covering_3d
    (K : Set (EuclideanSpace ℝ (Fin 3)))
    (hK_compact : IsCompact K)
    (hK_convex : Convex ℝ K)
    (hK_interior : (interior K).Nonempty) :
    ∃ (r : ℝ), 0 < r ∧ r < 1 ∧
      ∃ (v : Fin 8 → EuclideanSpace ℝ (Fin 3)),
        K ⊆ ⋃ i : Fin 8, (fun x => r • x + v i) '' K :=
  Hadwiger3D.hadwiger_covering_3d_main ⟨hK_compact, hK_convex, hK_interior⟩
