import TensorFit.Cyclic

/-!
# The exact number of terms with arbitrary real radicals for r ≥ 3

The coefficient restriction concerns only the first mode in the
lower bound. The four-step construction attains the bound without roots.
-/

noncomputable section
namespace TensorFit.Radical
open Matrix MeasureTheory Symmetry Lower Four

variable {N I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype N] [DecidableEq N] (S : Start N I) {w : Draw N I} {K : Subfield ℝ}

omit [DecidableEq N] [Fintype N] in
lemma nonsingular (hw : AlgebraicIndependent K w) (hr : 3 ≤ Fintype.card I)
    (hu : IsUnit (trim S.idx (Start.factor w 0)).det) (z : I → ℝ) (hn : z ≠ 0)
    (hz : ∀ i, z i ∈ closure (generated K (Start.tensor w))) (i : I) :
    coeff (trim S.idx (Start.factor w 0)) z i ≠ 0 := by
  intro h
  have all (j : I) : coeff (trim S.idx (Start.factor w 0)) z j = 0 :=
    transfer hw hr S.idx z hz i j h
  have hv : IsUnit (trim S.idx (Start.factor w 0))ᵀ := by
    rwa [isUnit_iff_isUnit_det, det_transpose]
  apply hn
  apply mulVec_injective_of_isUnit hv
  rw [mulVec_zero]
  ext j
  simp only [mulVec, dotProduct, transpose_apply, Pi.zero_apply]
  rw [← all j, coeff]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

omit [DecidableEq N] [Fintype N] in
lemma bound (hw : AlgebraicIndependent K w) (hr : 3 ≤ Fintype.card I)
    (h : ∀ d, IsUnit (trim S.idx (Start.factor w d)).det)
    (X Y Z : Matrix N J ℝ) (hX : Over (closure (generated K (Start.tensor w))) X)
    (he : Start.tensor w = target X Y Z) : 2 * Fintype.card I - 1 ≤ Fintype.card J := by
  refine count (closure (generated K (Start.tensor w))) _ _ _
    (trim S.idx X) (trim S.idx Y) (trim S.idx Z)
    (by omega) (h 1) (h 2) (nonsingular S hw hr (h 0)) (fun i j ↦ hX (S.idx i) j) ?_
  ext k i j
  rw [trim_entry, trim_entry]
  exact congrArg (fun T ↦ T (S.idx k) (S.idx i) (S.idx j)) he

include S in
theorem lower [Countable K] (hr : 3 ≤ Fintype.card I) (base : Draw N I)
    {v : NNReal} (hv : v ≠ 0) :
    ∀ᵐ w ∂smoothed base v, ∀ k : ℕ, ∀ X Y Z : Matrix N (Fin k) ℝ,
      Over (closure (generated K (Start.tensor w))) X →
      Start.tensor w = target X Y Z → 2 * Fintype.card I - 1 ≤ k := by
  have minors := (smoothed_ac base hv).ae_le (ae_all_iff.mpr (ae_trim S))
  filter_upwards [minors, ae_algebraicIndependent K base hv] with w hm hw k X Y Z hX he
  simpa only [Fintype.card_fin] using bound S hw hr hm X Y Z hX he

variable {n r : ℕ}

omit [Fintype N] [DecidableEq N] in
theorem lift_length {T : Array3 N} {L U : Subfield ℝ} {k : ℕ} (h : L ≤ U)
    (hk : k ∈ lengths L T) : k ∈ lengths U T := by
  obtain ⟨X, Y, Z, hx, hy, hz, eq⟩ := hk
  exact ⟨X, Y, Z, fun i j ↦ h (hx i j), fun i j ↦ h (hy i j),
    fun i j ↦ h (hz i j), eq⟩

theorem sharp (K : Subfield ℝ) [Countable K] (hr : 3 ≤ r) (hn : max 2 r ≤ n)
    (base : Draw (Fin n) (Fin r)) {v : NNReal} (hv : v ≠ 0) :
    ∀ᵐ w ∂smoothed base v, IsLeast (lengths (closure (generated K (Start.tensor w)))
      (Start.tensor w)) (2 * r - 1) := by
  obtain ⟨S⟩ := exists_start hn
  have lb := lower (K := K) S (by simpa using hr) base hv
  filter_upwards [lb, optimum K (by omega) hn base hv] with w hw h
  refine ⟨lift_length (subset _) h.1.1, ?_⟩
  rintro k ⟨X, Y, Z, hX, _, _, he⟩
  simpa using hw k X Y Z hX he

end TensorFit.Radical
