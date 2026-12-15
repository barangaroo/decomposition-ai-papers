import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

open Set MeasureTheory

/-!
# Standalone Zero-Custom-Definition Specification: `X(W) = 4`, `I(W) ≤ 8`, `c(W) ≤ 8`
# for 4D Bodies of Constant Width

All declarations in this file import standard Mathlib only and introduce zero custom definitions.
They specify:
1. Unconditional sharp X-ray lower bound `X(W) ≥ 4` for every compact convex body `W ⊂ ℝ⁴`
   with nonempty interior.
2. Unconditional Stage 1 constant-width geometry in `ℝ⁴` (nonempty interior, diameter bound,
   antipodal boundary map, strict convexity, normal-cone inner product bound `⟨u₁, u₂⟩ ≥ 1/2`).
3. Unconditional existence and uniqueness of left-invariant Borel Haar probability measure
   on `SO(4) = Matrix.specialOrthogonalGroup (Fin 4) ℝ`.
4. Unconditional trace bound for 3D-subspace normal cones (`s ≥ 1/3` whenever `Q(P₈)` fails to
   X-ray `C ⊂ L ∩ S³`).
5. Purely analytic Spectral Theorem for Jung contact simplices on `S² ⊂ c^⊥` (`w_i ≤ 1 - 2s`,
   `λ_i ≤ α`, `‖∑ t_i‖ ≤ (3 - 8s)/(1 - 2s)`, pairwise contact `⟨t_i, t_j⟩ ≤ -1/3`).
6. Unconditional analytic kills: small-cap kill (`s < 1/4`) and conic-slab zero-fail kill
   (`s ∈ (1/4, 1/3)` and `h < (1 - 3s)/(2(1 - s))`).
7. Exact 2-contact convex-combination predicate (`λ g₁ + (1 - λ) g₂ ≤ H_λ(α, s, τ)`).
8. Top-level Flyspeck reduction: assuming `p₈(C) < 2 σ̃₃(C)` for every positive-volume compact
   spherically convex `C ⊂ S³` of diameter `≤ π/3` (plus `μ(B₀) = 0`), every compact convex body
   `W ⊂ ℝ⁴` of constant width `d > 0` satisfies `X(W) = 4` (achieved by a positive-Haar-measure
   set of orthonormal frames), `I(W) ≤ 8`, and `c(W) ≤ 8` (8 uniform smaller homothets).
-/

/-- **Unconditional X-Ray Lower Bound (`X(W) ≥ 4`)**:
No three directions in `ℝ⁴` can X-ray every boundary point of a compact convex body `W ⊂ ℝ⁴`
with nonempty interior. -/
theorem constant_width_4d_lower_bound_xray
    (W : Set (EuclideanSpace ℝ (Fin 4)))
    (hW_compact : IsCompact W)
    (hW_convex : Convex ℝ W)
    (hW_interior : (interior W).Nonempty)
    (d : Fin 3 → EuclideanSpace ℝ (Fin 4)) :
    ¬ (∀ x ∈ frontier W, ∃ i : Fin 3, ∃ t : ℝ, x + t • d i ∈ interior W) := by
  sorry

/-- **Stage 1 Constant-Width Geometry in `ℝ⁴`**:
For every nonempty compact convex set `W ⊂ ℝ⁴` of constant width `2`, `W` has nonempty interior,
diameter `≤ 2`, antipodal point `x - 2 u ∈ ∂W` with `-u ∈ N_W(x - 2 u)` for every `x ∈ ∂W` and
`u ∈ N_W(x)`, unique boundary support point per unit normal (strict convexity), and normal-cone
inner product bound `⟨u₁, u₂⟩ ≥ 1/2` (`diam_{S³}(N_W(x)) ≤ π/3`). -/
theorem constant_width_4d_stage1_geometry
    (W : Set (EuclideanSpace ℝ (Fin 4)))
    (hW_compact : IsCompact W)
    (hW_convex : Convex ℝ W)
    (hW_nonempty : W.Nonempty)
    (hW_cw : ∀ u : EuclideanSpace ℝ (Fin 4), ‖u‖ = 1 →
      sSup ((fun x ↦ inner ℝ u x) '' W) + sSup ((fun x ↦ inner ℝ (-u) x) '' W) = 2) :
    (interior W).Nonempty ∧
    (∀ x ∈ W, ∀ y ∈ W, ‖x - y‖ ≤ 2) ∧
    (∀ x ∈ frontier W, ∀ u : EuclideanSpace ℝ (Fin 4),
      ‖u‖ = 1 → (∀ z ∈ W, inner ℝ u z ≤ inner ℝ u x) →
      x - (2 : ℝ) • u ∈ frontier W ∧
      ∀ z ∈ W, inner ℝ (-u) z ≤ inner ℝ (-u) (x - (2 : ℝ) • u)) ∧
    (∀ x ∈ frontier W, ∀ x' ∈ frontier W, ∀ u : EuclideanSpace ℝ (Fin 4),
      ‖u‖ = 1 → (∀ z ∈ W, inner ℝ u z ≤ inner ℝ u x) →
      (∀ z ∈ W, inner ℝ u z ≤ inner ℝ u x') → x = x') ∧
    (∀ x ∈ frontier W, ∀ u₁ u₂ : EuclideanSpace ℝ (Fin 4),
      ‖u₁‖ = 1 → (∀ z ∈ W, inner ℝ u₁ z ≤ inner ℝ u₁ x) →
      ‖u₂‖ = 1 → (∀ z ∈ W, inner ℝ u₂ z ≤ inner ℝ u₂ x) →
      (1 / 2 : ℝ) ≤ inner ℝ u₁ u₂) := by
  sorry

/-- **Existence and Uniqueness of Normalized Haar Probability Measure on `SO(4)`**:
There exists a unique left-invariant Borel probability measure on
`Matrix.specialOrthogonalGroup (Fin 4) ℝ`. -/
theorem constant_width_4d_so4_haar_exists_unique :
    ∃! (μ : @Measure (Matrix.specialOrthogonalGroup (Fin 4) ℝ) (borel _)),
      @Measure.IsMulLeftInvariant _ (borel _) _ μ ∧
      @IsProbabilityMeasure _ (borel _) μ := by
  sorry

/-- **Exact Trace Bound for Zero-Volume Subspace Normal Cones**:
If `C ⊆ S³` lies in a 3D subspace `n^⊥` (`‖n‖ = 1`) and in a spherical cap
`{u ∈ S³ | √(1 - s) ≤ ⟨u, c⟩}` with `c ∈ S³ ∩ n^⊥` and `s ∈ (0, 1]`, and a rotation `Q ∈ SO(4)`
fails to X-ray `C` via its four orthogonal axes `{Q e_j}` (i.e. every `(Q e_j)^⊥` intersects `C`),
then `1 / 3 ≤ s`. -/
theorem constant_width_4d_zero_volume_trace_bound
    (n c : EuclideanSpace ℝ (Fin 4))
    (hn : ‖n‖ = 1) (hc : ‖c‖ = 1) (hnc : inner ℝ n c = 0)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (C : Set (EuclideanSpace ℝ (Fin 4)))
    (hC_sub : C ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hC_plane : ∀ u ∈ C, inner ℝ n u = 0)
    (hC_cap : ∀ u ∈ C, Real.sqrt (1 - s) ≤ inner ℝ c u)
    (Q : Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hfail : ∀ j : Fin 4, ∃ u ∈ C,
      inner ℝ ((EuclideanSpace.equiv (Fin 4) ℝ).symm
        (Q.1.mulVec (EuclideanSpace.equiv (Fin 4) ℝ (EuclideanSpace.single j (1 : ℝ))))) u = 0) :
    (1 / 3 : ℝ) ≤ s := by
  sorry

/-- **Analytic Spectral Theorem for Jung Contact Simplices**:
For `s ∈ (1/4, 3/8]`, `α = 1/(2s) - 1`, and unit tangent contacts `t : Fin 4 → ℝ⁴` in `c^⊥`
with barycentric weights `w : Fin 4 → ℝ` (`0 ≤ w i`, `∑ w i = 1`, `∑ w i • t i = 0`) satisfying
`⟨t i, t j⟩ ≥ -α` for all `i ≠ j` with positive weights:
1. Every weight satisfies `w i ≤ 1 - 2s`.
2. Spectral bound: `∀ x, ∑ i, w i * ⟨t i, x⟩² ≤ α * ‖x‖²`.
3. Pairwise contact bound: `∃ i ≠ j`, `0 < w i ∧ 0 < w j ∧ ⟨t i, t j⟩ ≤ -1/3`.
4. Centroid bound (when all `w i > 0`): `‖∑ i, t i‖ ≤ (3 - 8s) / (1 - 2s)`. -/
theorem constant_width_4d_jung_spectral_theorem
    (s : ℝ) (hs0 : (1 / 4 : ℝ) < s) (hs1 : s ≤ 3 / 8)
    (t : Fin 4 → EuclideanSpace ℝ (Fin 4))
    (w : Fin 4 → ℝ)
    (ht_norm : ∀ i, ‖t i‖ = 1)
    (hw_nn : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i : Fin 4, w i = 1)
    (h_bary : ∑ i : Fin 4, w i • t i = 0)
    (h_sep : ∀ i j : Fin 4, i ≠ j → 0 < w i → 0 < w j → -(1 / (2 * s) - 1) ≤ inner ℝ (t i) (t j)) :
    (∀ i : Fin 4, w i ≤ 1 - 2 * s) ∧
    (∀ x : EuclideanSpace ℝ (Fin 4),
      ∑ i : Fin 4, w i * (inner ℝ (t i) x) ^ 2 ≤ (1 / (2 * s) - 1) * ‖x‖ ^ 2) ∧
    (∃ i j : Fin 4, i ≠ j ∧ 0 < w i ∧ 0 < w j ∧ inner ℝ (t i) (t j) ≤ -1 / 3) ∧
    ((∀ i : Fin 4, 0 < w i) → ‖∑ i : Fin 4, t i‖ ≤ (3 - 8 * s) / (1 - 2 * s)) := by
  sorry

/-- **Analytic Small-Cap Kill (`s < 1/4`)**:
Every spherical cap `Cap(c, √s)` with `0 ≤ s < 1/4` is X-rayed by EVERY rotation `Q ∈ SO(4)`
of the four orthogonal coordinate axes `{Q e_j}`. -/
theorem constant_width_4d_small_cap_kill
    (c : EuclideanSpace ℝ (Fin 4)) (hc : ‖c‖ = 1)
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1 / 4)
    (Q : Matrix.specialOrthogonalGroup (Fin 4) ℝ) :
    ∃ j : Fin 4, ∀ u : EuclideanSpace ℝ (Fin 4), ‖u‖ = 1 →
      Real.sqrt (1 - s) ≤ inner ℝ c u →
      inner ℝ ((EuclideanSpace.equiv (Fin 4) ℝ).symm
        (Q.1.mulVec (EuclideanSpace.equiv (Fin 4) ℝ (EuclideanSpace.single j (1 : ℝ))))) u ≠ 0 := by
  sorry

/-- **Analytic Conic-Slab Zero-Fail Kill (`s ∈ (1/4, 1/3)`, `h < (1 - 3s)/(2(1 - s))`)**:
For `s ∈ (1/4, 1/3)` and `0 ≤ h < (1 - 3s)/(2(1 - s))`, EVERY rotation `Q ∈ SO(4)` X-rays
the conic slab `{u ∈ S³ | √(1 - s) ≤ ⟨c, u⟩ ∧ |⟨n, u⟩| ≤ h ⟨c, u⟩}` via `{Q e_j}`. -/
theorem constant_width_4d_conic_slab_kill
    (c n : EuclideanSpace ℝ (Fin 4)) (hc : ‖c‖ = 1) (hn : ‖n‖ = 1) (hcn : inner ℝ c n = 0)
    (s h : ℝ) (hs0 : (1 / 4 : ℝ) < s) (hs1 : s < 1 / 3)
    (hh0 : 0 ≤ h) (hh1 : h < (1 - 3 * s) / (2 * (1 - s)))
    (Q : Matrix.specialOrthogonalGroup (Fin 4) ℝ) :
    ∃ j : Fin 4, ∀ u : EuclideanSpace ℝ (Fin 4), ‖u‖ = 1 →
      Real.sqrt (1 - s) ≤ inner ℝ c u →
      |inner ℝ n u| ≤ h * inner ℝ c u →
      inner ℝ ((EuclideanSpace.equiv (Fin 4) ℝ).symm
        (Q.1.mulVec (EuclideanSpace.equiv (Fin 4) ℝ (EuclideanSpace.single j (1 : ℝ))))) u ≠ 0 := by
  sorry

/-- **Exact 2-Contact Convex-Combination Predicate**:
Let `c ∈ S³`, `t₁, t₂ ∈ S³ ∩ c^⊥` with `⟨t₁, t₂⟩ = τ`, `s ∈ (1/4, 3/8]`, and
`v_i = √(1 - s) c + √s t_i`. If `q ∈ S³` with `α = ⟨q, c⟩ ≥ 0` satisfies `∃ u ∈ S³` with
`⟨q, u⟩ = 0`, `⟨c, u⟩ ≥ √(1 - s)`, `⟨v₁, u⟩ ≥ 1/2`, and `⟨v₂, u⟩ ≥ 1/2`, then for every
`λ ∈ [0, 1]`, setting `c_λτ = 2 λ (1 - λ) (1 - τ)`:
1. `λ ⟨q, t₁⟩ + (1 - λ) ⟨q, t₂⟩ ≤ (√(3/4 - s c_λτ) - α √(1 - s)) / √s`, and
2. Whenever `α² (3 - 4 s c_λτ) ≥ 1 - s`,
   `λ ⟨q, t₁⟩ + (1 - λ) ⟨q, t₂⟩ ≤ ((1/2 - s) α √(1 - s)) / (s √s) + √(((s - 1/4)/s² - c_λτ)(1 - α²/s))`. -/
theorem constant_width_4d_two_contact_predicate
    (c t₁ t₂ q u : EuclideanSpace ℝ (Fin 4))
    (hc : ‖c‖ = 1) (ht₁ : ‖t₁‖ = 1) (ht₂ : ‖t₂‖ = 1)
    (hct₁ : inner ℝ c t₁ = 0) (hct₂ : inner ℝ c t₂ = 0)
    (hq : ‖q‖ = 1) (hu : ‖u‖ = 1) (hqu : inner ℝ q u = 0)
    (s τ lam : ℝ) (hs0 : (1 / 4 : ℝ) < s) (hs1 : s ≤ 3 / 8)
    (hτ : inner ℝ t₁ t₂ = τ) (hτ_lo : 1 - 1 / (2 * s) ≤ τ) (hτ_hi : τ ≤ -1 / 3)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hα : 0 ≤ inner ℝ q c)
    (huc : Real.sqrt (1 - s) ≤ inner ℝ c u)
    (huv₁ : (1 / 2 : ℝ) ≤ inner ℝ (Real.sqrt (1 - s) • c + Real.sqrt s • t₁) u)
    (huv₂ : (1 / 2 : ℝ) ≤ inner ℝ (Real.sqrt (1 - s) • c + Real.sqrt s • t₂) u) :
    let α := inner ℝ q c
    let c_lt := 2 * lam * (1 - lam) * (1 - τ)
    let g_comb := lam * inner ℝ q t₁ + (1 - lam) * inner ℝ q t₂
    g_comb ≤ (Real.sqrt (3 / 4 - s * c_lt) - α * Real.sqrt (1 - s)) / Real.sqrt s ∧
    (1 - s ≤ α ^ 2 * (3 - 4 * s * c_lt) →
      g_comb ≤ ((1 / 2 - s) * α * Real.sqrt (1 - s)) / (s * Real.sqrt s) +
        Real.sqrt (((s - 1 / 4) / s ^ 2 - c_lt) * (1 - α ^ 2 / s))) := by
  sorry

/-- **General contact predicate**: the bounds `g ≤ g_L` and (when `1 - s ≤ α²(3 - 4 s c_w)`)
`g ≤ g_R` hold for `g = ⟨q, w⟩` and EVERY `w ⊥ c` with `‖w‖² = 1 - c_w` and
`⟨√(1-s) c + √s w, u⟩ ≥ 1/2`, not only for two-point combinations. -/
theorem constant_width_4d_contact_predicate_general
    (c w q u : EuclideanSpace ℝ (Fin 4))
    (hc : ‖c‖ = 1) (hcw : inner ℝ c w = 0) (cw : ℝ) (hw_sq : ‖w‖ ^ 2 = 1 - cw)
    (hq : ‖q‖ = 1) (hu : ‖u‖ = 1) (hqu : inner ℝ q u = 0)
    (s : ℝ) (hs0 : (1 / 4 : ℝ) < s) (hs1 : s ≤ 3 / 8)
    (hα : 0 ≤ inner ℝ q c)
    (huc : Real.sqrt (1 - s) ≤ inner ℝ c u)
    (huv : (1 / 2 : ℝ) ≤ inner ℝ (Real.sqrt (1 - s) • c + Real.sqrt s • w) u) :
    let α := inner ℝ q c
    let g := inner ℝ q w
    g ≤ (Real.sqrt (3 / 4 - s * cw) - α * Real.sqrt (1 - s)) / Real.sqrt s ∧
    (1 - s ≤ α ^ 2 * (3 - 4 * s * cw) →
      g ≤ ((1 / 2 - s) * α * Real.sqrt (1 - s)) / (s * Real.sqrt s) +
        Real.sqrt (((s - 1 / 4) / s ^ 2 - cw) * (1 - α ^ 2 / s))) := by
  sorry

/-- **Convex combinations of contacts**: if each contact point `√(1-s) c + √s tᵢ` has inner
product at least `1/2` with `u`, so does `√(1-s) c + √s (∑ λᵢ tᵢ)` for every probability vector `λ`. -/
theorem constant_width_4d_contact_convex_combination
    (c u : EuclideanSpace ℝ (Fin 4)) (t : Fin 4 → EuclideanSpace ℝ (Fin 4))
    (lam : Fin 4 → ℝ) (s : ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i, lam i = 1)
    (huv : ∀ i, (1 / 2 : ℝ) ≤ inner ℝ (Real.sqrt (1 - s) • c + Real.sqrt s • t i) u) :
    (1 / 2 : ℝ) ≤ inner ℝ (Real.sqrt (1 - s) • c + Real.sqrt s • ∑ i, lam i • t i) u := by
  sorry

/-- **Top-Level Flyspeck Reduction (`X(W) = 4`, `I(W) ≤ 8`, `c(W) ≤ 8`)**:
Assuming:
- `(hPosVol)` for every positive-3-volume compact spherically convex `C ⊂ S³` with
  `∀ u v ∈ C, 1/2 ≤ ⟨u, v⟩`, `2 π² · p₈(C) < 2 · σ₃(C)` (i.e. `p₈(C) < 2 σ̃₃(C)`), and
- `(hZeroVol)` the zero-volume bad-rotation set `B₀(W)` has `SO(4)` Haar measure `0`,
EVERY compact convex body `W ⊂ ℝ⁴` of constant width `d > 0` satisfies:
1. A strictly positive `SO(4)`-Haar-measure set of orthonormal frames `{Q e_j}` simultaneously
   X-rays `W` (4 lines) and illuminates `W` via `{± Q e_j}` (8 directions);
2. Sharp X-ray number `X(W) = 4` (4 orthogonal lines X-ray `W`, and no 3 lines X-ray `W`);
3. Illumination number `I(W) ≤ 8` (8 nonzero directions illuminate `W`);
4. Hadwiger covering number `c(W) ≤ 8` (8 uniform smaller positive homothets cover `W`). -/
theorem constant_width_4d_flyspeck_main
    (μ : @Measure (Matrix.specialOrthogonalGroup (Fin 4) ℝ) (borel _))
    (hμ_inv : @Measure.IsMulLeftInvariant _ (borel _) _ μ)
    (hμ_prob : @IsProbabilityMeasure _ (borel _) μ)
    (hPosVol : ∀ C : Set (EuclideanSpace ℝ (Fin 4)),
      C ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
      IsCompact C → C.Nonempty →
      (∀ u ∈ C, ∀ v ∈ C, ∀ a b : ℝ, 0 < a → 0 < b →
        ‖a • u + b • v‖⁻¹ • (a • u + b • v) ∈ C) →
      (∀ u ∈ C, ∀ v ∈ C, (1 / 2 : ℝ) ≤ inner ℝ u v) →
      0 < (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere.real
            (Subtype.val ⁻¹' C) →
      2 * Real.pi ^ 2 * (@Measure.real _ (borel _) μ
        {Q : Matrix.specialOrthogonalGroup (Fin 4) ℝ |
          ∀ j : Fin 4, ∃ u ∈ C,
            inner ℝ ((EuclideanSpace.equiv (Fin 4) ℝ).symm
              (Q.1.mulVec (EuclideanSpace.equiv (Fin 4) ℝ (EuclideanSpace.single j (1 : ℝ))))) u = 0}) <
      2 * (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere.real
            (Subtype.val ⁻¹' C))
    (W : Set (EuclideanSpace ℝ (Fin 4)))
    (d : ℝ) (hd : 0 < d)
    (hW_compact : IsCompact W)
    (hW_convex : Convex ℝ W)
    (hW_nonempty : W.Nonempty)
    (hW_cw : ∀ u : EuclideanSpace ℝ (Fin 4), ‖u‖ = 1 →
      sSup ((fun x ↦ inner ℝ u x) '' W) + sSup ((fun x ↦ inner ℝ (-u) x) '' W) = d)
    (hZeroVol : μ {Q : Matrix.specialOrthogonalGroup (Fin 4) ℝ |
      ∃ x ∈ frontier W,
        (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere.real
          (Subtype.val ⁻¹' {u : EuclideanSpace ℝ (Fin 4) |
            ‖u‖ = 1 ∧ ∀ z ∈ W, inner ℝ u z ≤ inner ℝ u x}) = 0 ∧
        ∀ j : Fin 4, ∃ u : EuclideanSpace ℝ (Fin 4),
          ‖u‖ = 1 ∧ (∀ z ∈ W, inner ℝ u z ≤ inner ℝ u x) ∧
          inner ℝ ((EuclideanSpace.equiv (Fin 4) ℝ).symm
            (Q.1.mulVec (EuclideanSpace.equiv (Fin 4) ℝ (EuclideanSpace.single j (1 : ℝ))))) u = 0} = 0) :
    0 < μ {Q : Matrix.specialOrthogonalGroup (Fin 4) ℝ |
      ∀ x ∈ frontier W, ∃ j : Fin 4,
        (∃ t : ℝ, x + t • ((EuclideanSpace.equiv (Fin 4) ℝ).symm
          (Q.1.mulVec (EuclideanSpace.equiv (Fin 4) ℝ (EuclideanSpace.single j (1 : ℝ))))) ∈ interior W)} ∧
    (∃ dir4 : Fin 4 → EuclideanSpace ℝ (Fin 4), (∀ j, dir4 j ≠ 0) ∧
      ∀ x ∈ frontier W, ∃ j : Fin 4, ∃ t : ℝ, x + t • dir4 j ∈ interior W) ∧
    (∀ dir3 : Fin 3 → EuclideanSpace ℝ (Fin 4),
      ¬ (∀ x ∈ frontier W, ∃ i : Fin 3, ∃ t : ℝ, x + t • dir3 i ∈ interior W)) ∧
    (∃ dir8 : Fin 8 → EuclideanSpace ℝ (Fin 4), (∀ i, dir8 i ≠ 0) ∧
      ∀ x ∈ frontier W, ∃ i : Fin 8, ∃ t : ℝ, 0 < t ∧ x + t • dir8 i ∈ interior W) ∧
    (∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ v : Fin 8 → EuclideanSpace ℝ (Fin 4),
      W ⊆ ⋃ i : Fin 8, (fun x ↦ r • x + v i) '' W) := by
  sorry
