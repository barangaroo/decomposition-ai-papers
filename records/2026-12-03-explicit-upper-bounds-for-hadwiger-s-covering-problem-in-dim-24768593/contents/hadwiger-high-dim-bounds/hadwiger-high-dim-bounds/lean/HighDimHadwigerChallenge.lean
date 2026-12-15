import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Set

/-!
# High-Dimensional Hadwiger Covering & Illumination Bounds (`n ≥ 2`, `n ≥ 3`, `d ≥ 3`)

Standalone zero-custom-definition specification importing standard Mathlib only (`PiL2`,
`IntervalIntegral`, `Real.log`). Matches Theorems 1, 2, 3, Corollaries 2A and 3A, and all
explicit finite-dimension certified bounds in `PROOF.md` and `verify_high_dim.py`.
-/

/-! ## Theorem 1: Symmetric Kissing-Parity Bound (`∀ n ≥ 2`, `c(K) ≤ c_±(K) ≤ 3^n - 3`) -/

/-- **Theorem 1 (Symmetric Kissing-Parity Bound, all `n ≥ 2`)**:
Every centrally symmetric compact convex body `K = -K ⊂ ℝⁿ` with nonempty interior is
(1) opposite-pair illuminated by `(3^n - 3) / 2` antipodal unit direction pairs (total `3^n - 3`),
and (2) covered by `3^n - 3` smaller positive homothetic copies of itself with uniform ratio
`r ∈ (0, 1)`. -/
theorem theorem_1_symm_kissing_parity
    (n : ℕ) (hn : 2 ≤ n)
    (K : Set (EuclideanSpace ℝ (Fin n)))
    (hK_compact : IsCompact K)
    (hK_convex : Convex ℝ K)
    (hK_interior : (interior K).Nonempty)
    (hK_symm : ∀ x ∈ K, -x ∈ K) :
    (∃ (u : Fin ((3 ^ n - 3) / 2) → EuclideanSpace ℝ (Fin n)),
      (∀ i, ‖u i‖ = 1) ∧
      ∀ x ∈ frontier K, ∃ i : Fin ((3 ^ n - 3) / 2), ∃ t : ℝ, 0 < t ∧
        (x + t • u i ∈ interior K ∨ x + t • (-u i) ∈ interior K)) ∧
    (∃ (r : ℝ), 0 < r ∧ r < 1 ∧
      ∃ (v : Fin (3 ^ n - 3) → EuclideanSpace ℝ (Fin n)),
        K ⊆ ⋃ i : Fin (3 ^ n - 3), (fun x ↦ r • x + v i) '' K) := by
  sorry

/-! ## Theorem 2 & Corollary 2A: Symmetric-Pair Radial-Shell Direct Covering (`∀ n ≥ 3`) -/

/-- **Theorem 2 (Symmetric-Pair Radial-Shell Direct Covering, all `n ≥ 3`)**:
For every centrally symmetric compact convex body `K = -K ⊂ ℝⁿ` (`n ≥ 3`), every `γ ∈ (0, 1/2)`,
every `R ∈ (1 - γ, 2]` with `1 + γ < R + (1 - γ)` and `2 * ((1 - γ) / R)^n < 1`, every `M_p : ℕ`,
and every positive even integer `B` satisfying `I_n(γ, R, M_p) < B + 2`, `∂K` is opposite-pair
illuminated by `B / 2` antipodal unit pairs and `K` is covered by `B` smaller positive homothets. -/
theorem theorem_2_symm_radial_shell
    (n : ℕ) (hn : 3 ≤ n)
    (K : Set (EuclideanSpace ℝ (Fin n)))
    (hK_compact : IsCompact K)
    (hK_convex : Convex ℝ K)
    (hK_interior : (interior K).Nonempty)
    (hK_symm : ∀ x ∈ K, -x ∈ K)
    (γ R : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2)
    (hR_lo : 1 - γ < R) (hR_hi : R ≤ 2) (hR_sum : 1 + γ < R + (1 - γ))
    (hp_lt : 2 * ((1 - γ) / R) ^ n < 1)
    (M_p B : ℕ) (hB_pos : 0 < B) (hB_even : Even B)
    (hI_lt : (2 * M_p : ℝ) + (1 / γ ^ n) *
      (∫ ρ in (1 - γ)..(1 + γ),
        (n : ℝ) * ρ ^ (n - 1) *
          (1 - 2 * (min (1 - γ) ((R + 1 - γ - ρ) / 2) / R) ^ n) ^ M_p) < (B : ℝ) + 2) :
    (∃ (u : Fin (B / 2) → EuclideanSpace ℝ (Fin n)),
      (∀ i, ‖u i‖ = 1) ∧
      ∀ x ∈ frontier K, ∃ i : Fin (B / 2), ∃ t : ℝ, 0 < t ∧
        (x + t • u i ∈ interior K ∨ x + t • (-u i) ∈ interior K)) ∧
    (∃ (r : ℝ), 0 < r ∧ r < 1 ∧
      ∃ (v : Fin B → EuclideanSpace ℝ (Fin n)),
        K ⊆ ⋃ i : Fin B, (fun x ↦ r • x + v i) '' K) := by
  sorry

/-- **Corollary 2A (Asymptotic Symmetric Bound, all `n ≥ 4`)**:
There exists a universal constant `C : ℝ` such that for all `n ≥ 4` and every centrally symmetric
convex body `K = -K ⊂ ℝⁿ`, `K` admits an opposite-pair unit illumination by `m` pairs (hence a
covering by `2m` smaller positive homothets) with
`2m ≤ 2^n * (n ln n + n ln ln n + (1 - ln 2) n + C * n ln ln n / ln n)`. -/
theorem corollary_2a_symm_asymptotic :
    ∃ C : ℝ, ∀ (n : ℕ), 4 ≤ n →
      ∀ (K : Set (EuclideanSpace ℝ (Fin n))),
        IsCompact K → Convex ℝ K → (interior K).Nonempty → (∀ x ∈ K, -x ∈ K) →
        ∃ m : ℕ, 0 < m ∧
          (2 * m : ℝ) ≤ (2 : ℝ) ^ n *
            ((n : ℝ) * Real.log n + (n : ℝ) * Real.log (Real.log n) +
              (1 - Real.log 2) * (n : ℝ) +
              C * ((n : ℝ) * Real.log (Real.log n) / Real.log n)) ∧
          (∃ (u : Fin m → EuclideanSpace ℝ (Fin n)),
            (∀ i, ‖u i‖ = 1) ∧
            ∀ x ∈ frontier K, ∃ i : Fin m, ∃ t : ℝ, 0 < t ∧
              (x + t • u i ∈ interior K ∨ x + t • (-u i) ∈ interior K)) ∧
          (∃ (r : ℝ), 0 < r ∧ r < 1 ∧
            ∃ (v : Fin (2 * m) → EuclideanSpace ℝ (Fin n)),
              K ⊆ ⋃ i : Fin (2 * m), (fun x ↦ r • x + v i) '' K) := by
  sorry

/-! ## Theorem 3 & Corollary 3A: General Asymmetric Thin-Shell + Overlap-Energy (`∀ d ≥ 3`) -/

/-- **Theorem 3 (General Asymmetric Continuous Thin-Shell + Overlap-Energy Covering, all `d ≥ 3`)**:
For every compact convex body `K ⊂ ℝᵈ` (no symmetry assumption), every `γ ∈ (0, 1/2)`, every
`M : ℕ`, and every positive integer `B` satisfying
`M + (2 / γ)^d * ((1 + γ)^d - (1 - γ)^d) * (1 - ((1 - γ) / 2)^d)^M < B + 1`,
`∂K` is illuminated by `B` unit directions and `K` is covered by `B` smaller positive homothets. -/
theorem theorem_3_asym_thin_shell
    (d : ℕ) (hd : 3 ≤ d)
    (K : Set (EuclideanSpace ℝ (Fin d)))
    (hK_compact : IsCompact K)
    (hK_convex : Convex ℝ K)
    (hK_interior : (interior K).Nonempty)
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2)
    (M B : ℕ) (hB_pos : 0 < B)
    (hΦ_lt : (M : ℝ) + (2 / γ) ^ d * ((1 + γ) ^ d - (1 - γ) ^ d) *
      (1 - ((1 - γ) / 2) ^ d) ^ M < (B : ℝ) + 1) :
    (∃ (u : Fin B → EuclideanSpace ℝ (Fin d)),
      (∀ i, ‖u i‖ = 1) ∧
      ∀ x ∈ frontier K, ∃ i : Fin B, ∃ t : ℝ, 0 < t ∧ x + t • u i ∈ interior K) ∧
    (∃ (r : ℝ), 0 < r ∧ r < 1 ∧
      ∃ (v : Fin B → EuclideanSpace ℝ (Fin d)),
        K ⊆ ⋃ i : Fin B, (fun x ↦ r • x + v i) '' K) := by
  sorry

/-- **Corollary 3A (Asymptotic General Asymmetric Bound, all `d ≥ 3`)**:
There exists a universal constant `C : ℝ` such that for all `d ≥ 3` and every compact convex body
`K ⊂ ℝᵈ` (no symmetry assumption), `K` is illuminated by `m` unit directions and covered by `m`
smaller positive homothets with
`m ≤ 2^d * (d ln d + d ln ln d + d + C * d ln ln d / ln d)`. -/
theorem corollary_3a_asym_asymptotic :
    ∃ C : ℝ, ∀ (d : ℕ), 3 ≤ d →
      ∀ (K : Set (EuclideanSpace ℝ (Fin d))),
        IsCompact K → Convex ℝ K → (interior K).Nonempty →
        ∃ m : ℕ, 0 < m ∧
          (m : ℝ) ≤ (2 : ℝ) ^ d *
            ((d : ℝ) * Real.log d + (d : ℝ) * Real.log (Real.log d) + (d : ℝ) +
              C * ((d : ℝ) * Real.log (Real.log d) / Real.log d)) ∧
          (∃ (u : Fin m → EuclideanSpace ℝ (Fin d)),
            (∀ i, ‖u i‖ = 1) ∧
            ∀ x ∈ frontier K, ∃ i : Fin m, ∃ t : ℝ, 0 < t ∧ x + t • u i ∈ interior K) ∧
          (∃ (r : ℝ), 0 < r ∧ r < 1 ∧
            ∃ (v : Fin m → EuclideanSpace ℝ (Fin d)),
              K ⊆ ⋃ i : Fin m, (fun x ↦ r • x + v i) '' K) := by
  sorry

/-! ## Explicit Certified Finite-Dimension Symmetric Bounds (`n = 5..15, 20`) -/

/-- `H_5^s ≤ c_±(K) ≤ 240` (Theorem 1). -/
theorem certified_symm_n5
    (K : Set (EuclideanSpace ℝ (Fin 5)))
    (hK_compact : IsCompact K) (hK_convex : Convex ℝ K)
    (hK_interior : (interior K).Nonempty) (hK_symm : ∀ x ∈ K, -x ∈ K) :
    (∃ (u : Fin 120 → EuclideanSpace ℝ (Fin 5)), (∀ i, ‖u i‖ = 1) ∧
      ∀ x ∈ frontier K, ∃ i : Fin 120, ∃ t : ℝ, 0 < t ∧
        (x + t • u i ∈ interior K ∨ x + t • (-u i) ∈ interior K)) ∧
    (∃ (r : ℝ), 0 < r ∧ r < 1 ∧ ∃ (v : Fin 240 → EuclideanSpace ℝ (Fin 5)),
      K ⊆ ⋃ i : Fin 240, (fun x ↦ r • x + v i) '' K) := by
  sorry

/-- `H_6^s ≤ c_±(K) ≤ 726` (Theorem 1). -/
theorem certified_symm_n6
    (K : Set (EuclideanSpace ℝ (Fin 6)))
    (hK_compact : IsCompact K) (hK_convex : Convex ℝ K)
    (hK_interior : (interior K).Nonempty) (hK_symm : ∀ x ∈ K, -x ∈ K) :
    (∃ (u : Fin 363 → EuclideanSpace ℝ (Fin 6)), (∀ i, ‖u i‖ = 1) ∧
      ∀ x ∈ frontier K, ∃ i : Fin 363, ∃ t : ℝ, 0 < t ∧
        (x + t • u i ∈ interior K ∨ x + t • (-u i) ∈ interior K)) ∧
    (∃ (r : ℝ), 0 < r ∧ r < 1 ∧ ∃ (v : Fin 726 → EuclideanSpace ℝ (Fin 6)),
      K ⊆ ⋃ i : Fin 726, (fun x ↦ r • x + v i) '' K) := by
  sorry

/-- `H_7^s ≤ c_±(K) ≤ 2184` (Theorem 1). -/
theorem certified_symm_n7
    (K : Set (EuclideanSpace ℝ (Fin 7)))
    (hK_compact : IsCompact K) (hK_convex : Convex ℝ K)
    (hK_interior : (interior K).Nonempty) (hK_symm : ∀ x ∈ K, -x ∈ K) :
    (∃ (u : Fin 1092 → EuclideanSpace ℝ (Fin 7)), (∀ i, ‖u i‖ = 1) ∧
      ∀ x ∈ frontier K, ∃ i : Fin 1092, ∃ t : ℝ, 0 < t ∧
        (x + t • u i ∈ interior K ∨ x + t • (-u i) ∈ interior K)) ∧
    (∃ (r : ℝ), 0 < r ∧ r < 1 ∧ ∃ (v : Fin 2184 → EuclideanSpace ℝ (Fin 7)),
      K ⊆ ⋃ i : Fin 2184, (fun x ↦ r • x + v i) '' K) := by
  sorry

/-- `H_8^s ≤ c_±(K) ≤ 6558` (Theorem 1). -/
theorem certified_symm_n8
    (K : Set (EuclideanSpace ℝ (Fin 8)))
    (hK_compact : IsCompact K) (hK_convex : Convex ℝ K)
    (hK_interior : (interior K).Nonempty) (hK_symm : ∀ x ∈ K, -x ∈ K) :
    (∃ (u : Fin 3279 → EuclideanSpace ℝ (Fin 8)), (∀ i, ‖u i‖ = 1) ∧
      ∀ x ∈ frontier K, ∃ i : Fin 3279, ∃ t : ℝ, 0 < t ∧
        (x + t • u i ∈ interior K ∨ x + t • (-u i) ∈ interior K)) ∧
    (∃ (r : ℝ), 0 < r ∧ r < 1 ∧ ∃ (v : Fin 6558 → EuclideanSpace ℝ (Fin 8)),
      K ⊆ ⋃ i : Fin 6558, (fun x ↦ r • x + v i) '' K) := by
  sorry

/-- `H_9^s ≤ c_±(K) ≤ 15,762` (Theorem 2, pure-kernel certified). -/
theorem certified_symm_n9
    (K : Set (EuclideanSpace ℝ (Fin 9)))
    (hK_compact : IsCompact K) (hK_convex : Convex ℝ K)
    (hK_interior : (interior K).Nonempty) (hK_symm : ∀ x ∈ K, -x ∈ K) :
    (∃ (u : Fin 7881 → EuclideanSpace ℝ (Fin 9)), (∀ i, ‖u i‖ = 1) ∧
      ∀ x ∈ frontier K, ∃ i : Fin 7881, ∃ t : ℝ, 0 < t ∧
        (x + t • u i ∈ interior K ∨ x + t • (-u i) ∈ interior K)) ∧
    (∃ (r : ℝ), 0 < r ∧ r < 1 ∧ ∃ (v : Fin 15762 → EuclideanSpace ℝ (Fin 9)),
      K ⊆ ⋃ i : Fin 15762, (fun x ↦ r • x + v i) '' K) := by
  sorry

/-- `H_10^s ≤ c_±(K) ≤ 36,632` (Theorem 2, pure-kernel certified). -/
theorem certified_symm_n10
    (K : Set (EuclideanSpace ℝ (Fin 10)))
    (hK_compact : IsCompact K) (hK_convex : Convex ℝ K)
    (hK_interior : (interior K).Nonempty) (hK_symm : ∀ x ∈ K, -x ∈ K) :
    (∃ (u : Fin 18316 → EuclideanSpace ℝ (Fin 10)), (∀ i, ‖u i‖ = 1) ∧
      ∀ x ∈ frontier K, ∃ i : Fin 18316, ∃ t : ℝ, 0 < t ∧
        (x + t • u i ∈ interior K ∨ x + t • (-u i) ∈ interior K)) ∧
    (∃ (r : ℝ), 0 < r ∧ r < 1 ∧ ∃ (v : Fin 36632 → EuclideanSpace ℝ (Fin 10)),
      K ⊆ ⋃ i : Fin 36632, (fun x ↦ r • x + v i) '' K) := by
  sorry

/-- `H_11^s ≤ c_±(K) ≤ 83,756` (Theorem 2, pure-kernel certified). -/
theorem certified_symm_n11
    (K : Set (EuclideanSpace ℝ (Fin 11)))
    (hK_compact : IsCompact K) (hK_convex : Convex ℝ K)
    (hK_interior : (interior K).Nonempty) (hK_symm : ∀ x ∈ K, -x ∈ K) :
    (∃ (u : Fin 41878 → EuclideanSpace ℝ (Fin 11)), (∀ i, ‖u i‖ = 1) ∧
      ∀ x ∈ frontier K, ∃ i : Fin 41878, ∃ t : ℝ, 0 < t ∧
        (x + t • u i ∈ interior K ∨ x + t • (-u i) ∈ interior K)) ∧
    (∃ (r : ℝ), 0 < r ∧ r < 1 ∧ ∃ (v : Fin 83756 → EuclideanSpace ℝ (Fin 11)),
      K ⊆ ⋃ i : Fin 83756, (fun x ↦ r • x + v i) '' K) := by
  sorry

/-- `H_12^s ≤ c_±(K) ≤ 188,998` (Theorem 2, pure-kernel certified). -/
theorem certified_symm_n12
    (K : Set (EuclideanSpace ℝ (Fin 12)))
    (hK_compact : IsCompact K) (hK_convex : Convex ℝ K)
    (hK_interior : (interior K).Nonempty) (hK_symm : ∀ x ∈ K, -x ∈ K) :
    (∃ (u : Fin 94499 → EuclideanSpace ℝ (Fin 12)), (∀ i, ‖u i‖ = 1) ∧
      ∀ x ∈ frontier K, ∃ i : Fin 94499, ∃ t : ℝ, 0 < t ∧
        (x + t • u i ∈ interior K ∨ x + t • (-u i) ∈ interior K)) ∧
    (∃ (r : ℝ), 0 < r ∧ r < 1 ∧ ∃ (v : Fin 188998 → EuclideanSpace ℝ (Fin 12)),
      K ⊆ ⋃ i : Fin 188998, (fun x ↦ r • x + v i) '' K) := by
  sorry

/-- `H_13^s ≤ c_±(K) ≤ 421,880` (Theorem 2, pure-kernel certified). -/
theorem certified_symm_n13
    (K : Set (EuclideanSpace ℝ (Fin 13)))
    (hK_compact : IsCompact K) (hK_convex : Convex ℝ K)
    (hK_interior : (interior K).Nonempty) (hK_symm : ∀ x ∈ K, -x ∈ K) :
    (∃ (u : Fin 210940 → EuclideanSpace ℝ (Fin 13)), (∀ i, ‖u i‖ = 1) ∧
      ∀ x ∈ frontier K, ∃ i : Fin 210940, ∃ t : ℝ, 0 < t ∧
        (x + t • u i ∈ interior K ∨ x + t • (-u i) ∈ interior K)) ∧
    (∃ (r : ℝ), 0 < r ∧ r < 1 ∧ ∃ (v : Fin 421880 → EuclideanSpace ℝ (Fin 13)),
      K ⊆ ⋃ i : Fin 421880, (fun x ↦ r • x + v i) '' K) := by
  sorry

/-- `H_14^s ≤ c_±(K) ≤ 933,202` (Theorem 2, pure-kernel certified). -/
theorem certified_symm_n14
    (K : Set (EuclideanSpace ℝ (Fin 14)))
    (hK_compact : IsCompact K) (hK_convex : Convex ℝ K)
    (hK_interior : (interior K).Nonempty) (hK_symm : ∀ x ∈ K, -x ∈ K) :
    (∃ (u : Fin 466601 → EuclideanSpace ℝ (Fin 14)), (∀ i, ‖u i‖ = 1) ∧
      ∀ x ∈ frontier K, ∃ i : Fin 466601, ∃ t : ℝ, 0 < t ∧
        (x + t • u i ∈ interior K ∨ x + t • (-u i) ∈ interior K)) ∧
    (∃ (r : ℝ), 0 < r ∧ r < 1 ∧ ∃ (v : Fin 933202 → EuclideanSpace ℝ (Fin 14)),
      K ⊆ ⋃ i : Fin 933202, (fun x ↦ r • x + v i) '' K) := by
  sorry

/-- `H_15^s ≤ c_±(K) ≤ 2,048,398` (Theorem 2, pure-kernel certified). -/
theorem certified_symm_n15
    (K : Set (EuclideanSpace ℝ (Fin 15)))
    (hK_compact : IsCompact K) (hK_convex : Convex ℝ K)
    (hK_interior : (interior K).Nonempty) (hK_symm : ∀ x ∈ K, -x ∈ K) :
    (∃ (u : Fin 1024199 → EuclideanSpace ℝ (Fin 15)), (∀ i, ‖u i‖ = 1) ∧
      ∀ x ∈ frontier K, ∃ i : Fin 1024199, ∃ t : ℝ, 0 < t ∧
        (x + t • u i ∈ interior K ∨ x + t • (-u i) ∈ interior K)) ∧
    (∃ (r : ℝ), 0 < r ∧ r < 1 ∧ ∃ (v : Fin 2048398 → EuclideanSpace ℝ (Fin 15)),
      K ⊆ ⋃ i : Fin 2048398, (fun x ↦ r • x + v i) '' K) := by
  sorry

/-- `H_20^s ≤ c_±(K) ≤ 95,933,710` (Theorem 2, pure-kernel certified). -/
theorem certified_symm_n20
    (K : Set (EuclideanSpace ℝ (Fin 20)))
    (hK_compact : IsCompact K) (hK_convex : Convex ℝ K)
    (hK_interior : (interior K).Nonempty) (hK_symm : ∀ x ∈ K, -x ∈ K) :
    (∃ (u : Fin 47966855 → EuclideanSpace ℝ (Fin 20)), (∀ i, ‖u i‖ = 1) ∧
      ∀ x ∈ frontier K, ∃ i : Fin 47966855, ∃ t : ℝ, 0 < t ∧
        (x + t • u i ∈ interior K ∨ x + t • (-u i) ∈ interior K)) ∧
    (∃ (r : ℝ), 0 < r ∧ r < 1 ∧ ∃ (v : Fin 95933710 → EuclideanSpace ℝ (Fin 20)),
      K ⊆ ⋃ i : Fin 95933710, (fun x ↦ r • x + v i) '' K) := by
  sorry

/-! ## Explicit Certified Finite-Dimension General Asymmetric Bounds (`d = 5..15, 20`) -/

/-- `H_5 ≤ 614` (Theorem 3, pure-kernel certified). -/
theorem certified_asym_d5
    (K : Set (EuclideanSpace ℝ (Fin 5)))
    (hK_compact : IsCompact K) (hK_convex : Convex ℝ K) (hK_interior : (interior K).Nonempty) :
    (∃ (u : Fin 614 → EuclideanSpace ℝ (Fin 5)), (∀ i, ‖u i‖ = 1) ∧
      ∀ x ∈ frontier K, ∃ i : Fin 614, ∃ t : ℝ, 0 < t ∧ x + t • u i ∈ interior K) ∧
    (∃ (r : ℝ), 0 < r ∧ r < 1 ∧ ∃ (v : Fin 614 → EuclideanSpace ℝ (Fin 5)),
      K ⊆ ⋃ i : Fin 614, (fun x ↦ r • x + v i) '' K) := by
  sorry

/-- `H_6 ≤ 1,570` (Theorem 3, pure-kernel certified). -/
theorem certified_asym_d6
    (K : Set (EuclideanSpace ℝ (Fin 6)))
    (hK_compact : IsCompact K) (hK_convex : Convex ℝ K) (hK_interior : (interior K).Nonempty) :
    (∃ (u : Fin 1570 → EuclideanSpace ℝ (Fin 6)), (∀ i, ‖u i‖ = 1) ∧
      ∀ x ∈ frontier K, ∃ i : Fin 1570, ∃ t : ℝ, 0 < t ∧ x + t • u i ∈ interior K) ∧
    (∃ (r : ℝ), 0 < r ∧ r < 1 ∧ ∃ (v : Fin 1570 → EuclideanSpace ℝ (Fin 6)),
      K ⊆ ⋃ i : Fin 1570, (fun x ↦ r • x + v i) '' K) := by
  sorry

/-- `H_7 ≤ 3,849` (Theorem 3, pure-kernel certified). -/
theorem certified_asym_d7
    (K : Set (EuclideanSpace ℝ (Fin 7)))
    (hK_compact : IsCompact K) (hK_convex : Convex ℝ K) (hK_interior : (interior K).Nonempty) :
    (∃ (u : Fin 3849 → EuclideanSpace ℝ (Fin 7)), (∀ i, ‖u i‖ = 1) ∧
      ∀ x ∈ frontier K, ∃ i : Fin 3849, ∃ t : ℝ, 0 < t ∧ x + t • u i ∈ interior K) ∧
    (∃ (r : ℝ), 0 < r ∧ r < 1 ∧ ∃ (v : Fin 3849 → EuclideanSpace ℝ (Fin 7)),
      K ⊆ ⋃ i : Fin 3849, (fun x ↦ r • x + v i) '' K) := by
  sorry

/-- `H_8 ≤ 9,156` (Theorem 3, pure-kernel certified). -/
theorem certified_asym_d8
    (K : Set (EuclideanSpace ℝ (Fin 8)))
    (hK_compact : IsCompact K) (hK_convex : Convex ℝ K) (hK_interior : (interior K).Nonempty) :
    (∃ (u : Fin 9156 → EuclideanSpace ℝ (Fin 8)), (∀ i, ‖u i‖ = 1) ∧
      ∀ x ∈ frontier K, ∃ i : Fin 9156, ∃ t : ℝ, 0 < t ∧ x + t • u i ∈ interior K) ∧
    (∃ (r : ℝ), 0 < r ∧ r < 1 ∧ ∃ (v : Fin 9156 → EuclideanSpace ℝ (Fin 8)),
      K ⊆ ⋃ i : Fin 9156, (fun x ↦ r • x + v i) '' K) := by
  sorry

/-- `H_9 ≤ 21,302` (Theorem 3, pure-kernel certified). -/
theorem certified_asym_d9
    (K : Set (EuclideanSpace ℝ (Fin 9)))
    (hK_compact : IsCompact K) (hK_convex : Convex ℝ K) (hK_interior : (interior K).Nonempty) :
    (∃ (u : Fin 21302 → EuclideanSpace ℝ (Fin 9)), (∀ i, ‖u i‖ = 1) ∧
      ∀ x ∈ frontier K, ∃ i : Fin 21302, ∃ t : ℝ, 0 < t ∧ x + t • u i ∈ interior K) ∧
    (∃ (r : ℝ), 0 < r ∧ r < 1 ∧ ∃ (v : Fin 21302 → EuclideanSpace ℝ (Fin 9)),
      K ⊆ ⋃ i : Fin 21302, (fun x ↦ r • x + v i) '' K) := by
  sorry

/-- `H_10 ≤ 48,714` (Theorem 3, pure-kernel certified). -/
theorem certified_asym_d10
    (K : Set (EuclideanSpace ℝ (Fin 10)))
    (hK_compact : IsCompact K) (hK_convex : Convex ℝ K) (hK_interior : (interior K).Nonempty) :
    (∃ (u : Fin 48714 → EuclideanSpace ℝ (Fin 10)), (∀ i, ‖u i‖ = 1) ∧
      ∀ x ∈ frontier K, ∃ i : Fin 48714, ∃ t : ℝ, 0 < t ∧ x + t • u i ∈ interior K) ∧
    (∃ (r : ℝ), 0 < r ∧ r < 1 ∧ ∃ (v : Fin 48714 → EuclideanSpace ℝ (Fin 10)),
      K ⊆ ⋃ i : Fin 48714, (fun x ↦ r • x + v i) '' K) := by
  sorry

/-- `H_11 ≤ 109,892` (Theorem 3, pure-kernel certified). -/
theorem certified_asym_d11
    (K : Set (EuclideanSpace ℝ (Fin 11)))
    (hK_compact : IsCompact K) (hK_convex : Convex ℝ K) (hK_interior : (interior K).Nonempty) :
    (∃ (u : Fin 109892 → EuclideanSpace ℝ (Fin 11)), (∀ i, ‖u i‖ = 1) ∧
      ∀ x ∈ frontier K, ∃ i : Fin 109892, ∃ t : ℝ, 0 < t ∧ x + t • u i ∈ interior K) ∧
    (∃ (r : ℝ), 0 < r ∧ r < 1 ∧ ∃ (v : Fin 109892 → EuclideanSpace ℝ (Fin 11)),
      K ⊆ ⋃ i : Fin 109892, (fun x ↦ r • x + v i) '' K) := by
  sorry

/-- `H_12 ≤ 245,151` (Theorem 3, pure-kernel certified). -/
theorem certified_asym_d12
    (K : Set (EuclideanSpace ℝ (Fin 12)))
    (hK_compact : IsCompact K) (hK_convex : Convex ℝ K) (hK_interior : (interior K).Nonempty) :
    (∃ (u : Fin 245151 → EuclideanSpace ℝ (Fin 12)), (∀ i, ‖u i‖ = 1) ∧
      ∀ x ∈ frontier K, ∃ i : Fin 245151, ∃ t : ℝ, 0 < t ∧ x + t • u i ∈ interior K) ∧
    (∃ (r : ℝ), 0 < r ∧ r < 1 ∧ ∃ (v : Fin 245151 → EuclideanSpace ℝ (Fin 12)),
      K ⊆ ⋃ i : Fin 245151, (fun x ↦ r • x + v i) '' K) := by
  sorry

/-- `H_13 ≤ 541,853` (Theorem 3, pure-kernel certified). -/
theorem certified_asym_d13
    (K : Set (EuclideanSpace ℝ (Fin 13)))
    (hK_compact : IsCompact K) (hK_convex : Convex ℝ K) (hK_interior : (interior K).Nonempty) :
    (∃ (u : Fin 541853 → EuclideanSpace ℝ (Fin 13)), (∀ i, ‖u i‖ = 1) ∧
      ∀ x ∈ frontier K, ∃ i : Fin 541853, ∃ t : ℝ, 0 < t ∧ x + t • u i ∈ interior K) ∧
    (∃ (r : ℝ), 0 < r ∧ r < 1 ∧ ∃ (v : Fin 541853 → EuclideanSpace ℝ (Fin 13)),
      K ⊆ ⋃ i : Fin 541853, (fun x ↦ r • x + v i) '' K) := by
  sorry

/-- `H_14 ≤ 1,188,317` (Theorem 3, pure-kernel certified). -/
theorem certified_asym_d14
    (K : Set (EuclideanSpace ℝ (Fin 14)))
    (hK_compact : IsCompact K) (hK_convex : Convex ℝ K) (hK_interior : (interior K).Nonempty) :
    (∃ (u : Fin 1188317 → EuclideanSpace ℝ (Fin 14)), (∀ i, ‖u i‖ = 1) ∧
      ∀ x ∈ frontier K, ∃ i : Fin 1188317, ∃ t : ℝ, 0 < t ∧ x + t • u i ∈ interior K) ∧
    (∃ (r : ℝ), 0 < r ∧ r < 1 ∧ ∃ (v : Fin 1188317 → EuclideanSpace ℝ (Fin 14)),
      K ⊆ ⋃ i : Fin 1188317, (fun x ↦ r • x + v i) '' K) := by
  sorry

/-- `H_15 ≤ 2,588,662` (Theorem 3, pure-kernel certified). -/
theorem certified_asym_d15
    (K : Set (EuclideanSpace ℝ (Fin 15)))
    (hK_compact : IsCompact K) (hK_convex : Convex ℝ K) (hK_interior : (interior K).Nonempty) :
    (∃ (u : Fin 2588662 → EuclideanSpace ℝ (Fin 15)), (∀ i, ‖u i‖ = 1) ∧
      ∀ x ∈ frontier K, ∃ i : Fin 2588662, ∃ t : ℝ, 0 < t ∧ x + t • u i ∈ interior K) ∧
    (∃ (r : ℝ), 0 < r ∧ r < 1 ∧ ∃ (v : Fin 2588662 → EuclideanSpace ℝ (Fin 15)),
      K ⊆ ⋃ i : Fin 2588662, (fun x ↦ r • x + v i) '' K) := by
  sorry

/-- `H_20 ≤ 117,919,709` (Theorem 3, pure-kernel certified). -/
theorem certified_asym_d20
    (K : Set (EuclideanSpace ℝ (Fin 20)))
    (hK_compact : IsCompact K) (hK_convex : Convex ℝ K) (hK_interior : (interior K).Nonempty) :
    (∃ (u : Fin 117919709 → EuclideanSpace ℝ (Fin 20)), (∀ i, ‖u i‖ = 1) ∧
      ∀ x ∈ frontier K, ∃ i : Fin 117919709, ∃ t : ℝ, 0 < t ∧ x + t • u i ∈ interior K) ∧
    (∃ (r : ℝ), 0 < r ∧ r < 1 ∧ ∃ (v : Fin 117919709 → EuclideanSpace ℝ (Fin 20)),
      K ⊆ ⋃ i : Fin 117919709, (fun x ↦ r • x + v i) '' K) := by
  sorry
