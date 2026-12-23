import TensorFit.ShortLoss
import TensorFit.Optimal

/-!
# Exact fit at the entry-field width under Gaussian perturbations
-/

noncomputable section
namespace TensorFit.Three
open Matrix MeasureTheory

variable {n r m : ℕ} {t : Fin m → ℝ}

/-- For a tall factor we can use r coordinates distinct from the fixed
column hit in the first update. No restriction is needed in the square case. -/
lemma frame_away (hn : r ≤ n) (a : Fin n) :
    ∃ f : Fin r ↪ Fin n, r < n → ∀ i, a ≠ f i := by
  by_cases hr : r < n
  · cases n with
    | zero => omega
    | succ n =>
      let u := Fin.castLEEmb (show r ≤ n by omega)
      refine ⟨u.trans ⟨a.succAbove, Fin.succAbove_right_injective⟩, fun _ i ↦ ?_⟩
      exact a.ne_succAbove (u i)
  exact ⟨Fin.castLEEmb hn, fun h ↦ (hr h).elim⟩

lemma residual_range (S : Start (Fin n) (Fin r)) (a : Fin n)
    (hS : r < n → ∀ i, a ≠ S.idx i) {B : Matrix (Fin n) (Fin r) ℝ}
    (hN : IsUnit (Bᵀ * S.W).det) (z : Fin r → ℝ) :
    ∃ u : Fin n → ℝ, (r < Fintype.card (Fin n) → u a = 0) ∧ Bᵀ *ᵥ u = z := by
  refine ⟨S.W *ᵥ ((Bᵀ * S.W)⁻¹ *ᵥ z), ?_, ?_⟩
  · intro h
    rw [Fintype.card_fin] at h
    simp [mulVec, dotProduct, Start.W, hS h]
  rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_nonsing_inv _ hN, one_mulVec]

lemma renormalize (A B C : Matrix (Fin n) (Fin r) ℝ) (g : Fin n)
    (hu : ∀ i, C g i ≠ 0) (k : Fin n) :
    target A B C k = (A * diagonal (C g)) *
      diagonal (fun i ↦ C k i / C g i) * Bᵀ := by
  rw [Matrix.mul_assoc A, diagonal_mul_diagonal]
  have h (i : Fin r) : C g i * (C k i / C g i) = C k i := by
    field_simp [hu i]
  simp only [h]
  rfl

lemma ae_row (a : Fin n) :
    ∀ᵐ w : Draw (Fin n) (Fin r), ∀ i, Start.factor w 1 a i ≠ 0 := by
  apply ae_all_iff.mpr
  intro i
  let z : Draw (Fin n) (Fin r) := fun _ ↦ 1
  exact (OnLines.coord z (1, a, i)).ae_ne one_ne_zero volume

theorem at_start (hr : 2 ≤ r) (hn : r ≤ n) (hm : m = 2 * (r-1) + 1)
    (ht : Function.Injective t) (hp : ∀ j, 0 < t j)
    (g h a : Fin n) (hgh : g ≠ h) (base : Draw (Fin n) (Fin r)) {v : NNReal}
    (hv : v ≠ 0) :
    ∀ᵐ w ∂smoothed base v, Success r t g h a (Start.tensor w) := by
  obtain ⟨idx, hidx⟩ := frame_away hn a
  let S : Start (Fin n) (Fin r) := ⟨idx, g, h, hgh⟩
  let cfg : Four.Config (Fin r) (Fin m) := ⟨⟨0, by omega⟩, t⟩
  filter_upwards [S.regular cfg hp base hv, (smoothed_ac base hv).ae_le (ae_row a)]
    with w hreg ha
  obtain ⟨hA, hB, reg⟩ := hreg
  let A := Start.factor w 0
  let B := Start.factor w 1
  let C := Start.factor w 2
  have hu : ∀ i, C g i ≠ 0 := reg.hu
  have Q : Model t g h a (Start.tensor w) (A * diagonal (C g)) B (S.data w).d := by
    refine ⟨hr, hm, hgh, ht, reg.hd, reg.hsep, ha,
      injective_mul hA (Witness.Regular.det hu), residual_range S a hidx reg.hU,
      hB, rfl, renormalize A B C g hu h, ?_⟩
    refine ⟨of fun k i ↦ C k i / C g i, funext fun k ↦ ?_⟩
    exact renormalize A B C g hu k
  exact Q.success

/-- All coordinate choices succeed on the same probability-one event. -/
theorem three_updates (hr : 2 ≤ r) (hn : r ≤ n) (base : Draw (Fin n) (Fin r))
    {v : NNReal} (hv : v ≠ 0) :
    ∀ᵐ w ∂smoothed base v, ∀ g h a : Fin n, g ≠ h →
      Success r (Four.standard (by omega : 0 < r)).t g h a (Start.tensor w) := by
  have hm : 2 * r - 1 = 2 * (r - 1) + 1 := by omega
  have pos : 0 < r := by omega
  have hp (j : Fin (2*r-1)) : 0 < (Four.standard pos).t j := by
    simp only [Four.standard]
    positivity
  have ht : Function.Injective (Four.standard pos).t := by
    intro i j he
    simp only [Four.standard] at he
    have hden : (2 : ℝ) * r ≠ 0 := by positivity
    have eq := add_right_cancel ((div_left_inj' hden).mp he)
    exact Fin.ext (by exact_mod_cast eq)
  refine ae_all_iff.mpr fun g ↦ ae_all_iff.mpr fun h ↦ ae_all_iff.mpr fun a ↦ ?_
  by_cases hgh : g = h
  · exact ae_of_all _ fun _ hg ↦ (hg hgh).elim
  filter_upwards [at_start hr hn hm ht hp g h a hgh base hv] with w hw
  exact fun _ ↦ hw

/-- Joint statement with the independently obtained exact field rank. -/
theorem at_field_width (K : Subfield ℝ) [Countable K] (hr : 2 ≤ r) (hn : r ≤ n)
    (base : Draw (Fin n) (Fin r)) {v : NNReal} (hv : v ≠ 0) :
    ∀ᵐ w ∂smoothed base v,
      IsLeast (lengths (Symmetry.generated K (Start.tensor w)) (Start.tensor w)) (2*r-1) ∧
      ∀ g h a : Fin n, g ≠ h →
        Success r (Four.standard (by omega : 0 < r)).t g h a (Start.tensor w) := by
  filter_upwards [optimum K (by omega : 0 < r) (by omega) base hv, three_updates hr hn base hv]
    with w h h'
  exact ⟨h.1, h'⟩

end TensorFit.Three
