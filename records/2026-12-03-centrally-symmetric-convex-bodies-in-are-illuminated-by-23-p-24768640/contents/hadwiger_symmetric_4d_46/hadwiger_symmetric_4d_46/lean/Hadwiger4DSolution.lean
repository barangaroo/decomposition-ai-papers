import Mathlib.Analysis.InnerProductSpace.PiL2
import Solution.Main4D

open Set

/-- **4D Centrally Symmetric Hadwiger Bound (Origin-Symmetric Homothet Pairs Form, `H_4^s ≤ 46`)**:
Exact zero-custom-definition specification matching `Hadwiger4DChallenge.lean`. -/
theorem hadwiger_4d_origin_symmetric_covering
    (K : Set (EuclideanSpace ℝ (Fin 4)))
    (hK_compact : IsCompact K)
    (hK_convex : Convex ℝ K)
    (hK_interior : (interior K).Nonempty)
    (hK_symm : ∀ x, x ∈ K ↔ -x ∈ K) :
    ∃ (r : ℝ), 0 < r ∧ r < 1 ∧
      ∃ (v : Fin 23 → EuclideanSpace ℝ (Fin 4)),
        K ⊆ ⋃ i : Fin 23, ((fun x ↦ r • x + v i) '' K ∪ (fun x ↦ r • x - v i) '' K) :=
  Hadwiger4D.Main4D.origin_symmetric_4d_covering ⟨hK_compact, hK_convex, hK_interior⟩ hK_symm

/-- **4D Centrally Symmetric Hadwiger Bound (Arbitrary Center, `H_4^s ≤ 46`)**:
Exact zero-custom-definition specification matching `Hadwiger4DChallenge.lean`. -/
theorem hadwiger_4d_centrally_symmetric_covering
    (K : Set (EuclideanSpace ℝ (Fin 4)))
    (hK_compact : IsCompact K)
    (hK_convex : Convex ℝ K)
    (hK_interior : (interior K).Nonempty)
    (c : EuclideanSpace ℝ (Fin 4))
    (hK_symm : ∀ x, c + x ∈ K ↔ c - x ∈ K) :
    ∃ (r : ℝ), 0 < r ∧ r < 1 ∧
      ∃ (v : Fin 46 → EuclideanSpace ℝ (Fin 4)),
        K ⊆ ⋃ i : Fin 46, (fun x ↦ r • x + v i) '' K :=
  Hadwiger4D.Main4D.centrally_symmetric_4d_covering ⟨hK_compact, hK_convex, hK_interior⟩ c hK_symm

/-- **4D Centrally Symmetric Opposite-Pair Illumination (`c_±(K) ≤ 46`)**:
Exact zero-custom-definition specification matching `Hadwiger4DChallenge.lean`. -/
theorem hadwiger_4d_opposite_pairs_illumination
    (K : Set (EuclideanSpace ℝ (Fin 4)))
    (hK_compact : IsCompact K)
    (hK_convex : Convex ℝ K)
    (hK_interior : (interior K).Nonempty)
    (c : EuclideanSpace ℝ (Fin 4))
    (hK_symm : ∀ x, c + x ∈ K ↔ c - x ∈ K) :
    ∃ (d : Fin 23 → EuclideanSpace ℝ (Fin 4)), (∀ i, d i ≠ 0) ∧
      ∀ x ∈ frontier K, ∃ i : Fin 23,
        (∃ t : ℝ, 0 < t ∧ x + t • d i ∈ interior K) ∨
        (∃ t : ℝ, 0 < t ∧ x + t • (-d i) ∈ interior K) :=
  Hadwiger4D.Main4D.centrally_symmetric_4d_illumination ⟨hK_compact, hK_convex, hK_interior⟩ c hK_symm

/-- **General-`n` Quadratic John-Cone Outer Bound (`n ≥ 3`, Lemma 3 of `PROOF.md` / Lemma 2 of
`PROOF_5D.md`)**:
Exact zero-custom-definition specification matching `Hadwiger4DChallenge.lean`. -/
theorem quadratic_john_cone_bound_nd
    (n : ℕ) (hn : 3 ≤ n)
    (m : ℕ) (v : Fin m → EuclideanSpace ℝ (Fin n)) (c : Fin m → ℝ)
    (hv_norm : ∀ s : Fin m, ‖v s‖ = 1)
    (hc_pos : ∀ s : Fin m, 0 < c s)
    (hc_sum : ∑ s : Fin m, c s = (n : ℝ))
    (hdecomp : ∀ x y : EuclideanSpace ℝ (Fin n),
      inner ℝ x y = ∑ s : Fin m, c s * inner ℝ (v s) x * inner ℝ (v s) y)
    (R : ℝ) (hR : Real.sqrt ((n : ℝ) - 1) < R)
    (e : EuclideanSpace ℝ (Fin n)) (he_norm : ‖e‖ = 1)
    (he_mem : ∀ s : Fin m, |inner ℝ (v s) (R • e)| ≤ 1)
    (x : EuclideanSpace ℝ (Fin n))
    (hx_mem : ∀ s : Fin m, |inner ℝ (v s) x| ≤ 1)
    (hx_perp : 1 ≤ ‖x - (inner ℝ e x) • e‖) :
    |inner ℝ e x| +
      ((R ^ 2 - ((n : ℝ) - 1)) / Real.sqrt (R ^ 2 - 1)) * ‖x - (inner ℝ e x) • e‖ ≤ R :=
  Hadwiger4D.JohnCone.quadratic_john_cone_bound_nd n hn m v c hv_norm hc_pos hc_sum hdecomp
    R hR e he_norm he_mem x hx_mem hx_perp
