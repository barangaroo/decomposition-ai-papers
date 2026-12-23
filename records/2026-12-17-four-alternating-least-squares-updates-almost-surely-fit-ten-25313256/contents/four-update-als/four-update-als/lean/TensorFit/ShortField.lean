import TensorFit.ShortSmoothed

/-!
# The three update outputs lie in the field of the input

The first selection is defined by a simultaneous linear system. Here
we exhibit field operations isolating its unique solution. The formula
in this proof is not needed in the minimization rule.
-/

noncomputable section
namespace TensorFit.Three
open Matrix MeasureTheory Symmetry Four

variable {N : Type*} [Fintype N] {m r n : ℕ} {t : Fin m → ℝ} {K : Subfield ℝ}
    {g h a : N} {T : Array3 N} {X : Matrix N (Fin m) ℝ}

lemma first_over (ht : Function.Injective t) (hk : ∀ j, t j ∈ K)
    (hT : ∀ k, Over K (T k)) (hf : First r t g h a T X)
    {L : Matrix N N ℝ} (ho : Over K L) (he : L * T g = T h) :
    Over K X := by
  have mom (l : ℕ) (hl : l < m) (i : N) : moment t X l i ∈ K := by
    induction l generalizing i with
    | zero => rw [hf.1]; exact hT g _ _
    | succ l ih =>
      obtain ⟨z, _, h₁, h₂⟩ := hf.2.2 l hl
      rw [← h₂, ← he, ← mulVec_mulVec, h₁, mulVec, dotProduct]
      exact K.sum_mem fun j _ ↦ K.mul_mem (ho i j) (ih (by omega) j)
  have hXV : Over K (X * vandermonde t) := fun i j ↦ mom j.val j.isLt i
  have hV : Over K (vandermonde t) := fun i j ↦ K.pow_mem (hk i) _
  simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (unit_vander ht), Matrix.mul_one]
    using hXV.mul hV.inv

lemma slices_linked [DecidableEq N] (S : Start N (Fin r))
    {A B C : Matrix N (Fin r) ℝ} (he : T = target A B C)
    (hT : ∀ k, Over K (T k)) (hA : Function.Injective A.mulVec)
    (hg : ∀ i, C S.g i ≠ 0) (hN : IsUnit (Bᵀ * S.W).det) :
    ∃ L : Matrix N N ℝ, Over K L ∧ L * T S.g = T S.h := by
  let G := T S.g * S.W
  let H := T S.h * S.W
  have hW : Over K S.W := by
    intro i j
    by_cases e : i = S.idx j <;> simp [Start.W, e]
  have hG : Over K G := (hT _).mul hW
  have hH : Over K H := (hT _).mul hW
  have hi : Function.Injective G.mulVec := by
    unfold G
    rw [he, target, Matrix.mul_assoc]
    exact injective_mul (injective_mul hA (Witness.Regular.det hg)) hN
  let L := H * (Gᵀ * G)⁻¹ * Gᵀ
  refine ⟨L, (hH.mul (hG.tr.mul hG).inv).mul hG.tr, ?_⟩
  have link : L * G = H := by
    unfold L
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (gram_unit hi), Matrix.mul_one]
  let U := (Bᵀ * S.W)⁻¹ * Bᵀ
  have recovers (k : N) : T k * S.W * U = T k := by
    rw [he, target, Matrix.mul_assoc (A * diagonal (C k)), Matrix.mul_assoc]
    unfold U
    rw [← Matrix.mul_assoc (Bᵀ * S.W), Matrix.mul_nonsing_inv _ hN, Matrix.one_mul]
  exact calc
    L * T S.g = L * (G * U) := by rw [show G * U = T S.g from recovers _]
    _ = H * U := by rw [← Matrix.mul_assoc, link]
    _ = T S.h := recovers _

/-- Membership of the three matrices actually returned by the updates. -/
def InField (K : Subfield ℝ) (r : ℕ) (t : Fin m → ℝ) (g h a : N) (T : Array3 N) : Prop :=
  let X := first r t g h a T
  let Y := second r t g T X
  let Z := third T X Y
  Over K X ∧ Over K Y ∧ Over K Z

lemma outputs_over [DecidableEq N] (S : Start N (Fin r)) (a : N)
    {A B C : Matrix N (Fin r) ℝ} (he : T = target A B C)
    (ht : Function.Injective t) (hk : ∀ j, t j ∈ K)
    (hT : ∀ k, Over K (T k)) (hA : Function.Injective A.mulVec)
    (hg : ∀ i, C S.g i ≠ 0) (hN : IsUnit (Bᵀ * S.W).det)
    (hs : Three.Success r t S.g S.h a T) : InField K r t S.g S.h a T := by
  obtain ⟨L, ho, hl⟩ := slices_linked S he hT hA hg hN
  have hX := first_over ht hk hT hs.1 ho hl
  have hV : Over K (powers t r) := fun i j ↦ K.pow_mem (hk i) _
  have hY := ((hT S.g).tr.solve (hX.mul hV)).mul hV.tr
  refine ⟨hX, hY, ?_⟩
  apply Over.solve
  · exact fun i pair ↦ hT i pair.1 pair.2
  exact fun pair j ↦ K.mul_mem (hX pair.1 j) (hY pair.2 j)

/-- Almost surely the three updates work, attain the field minimum
and use no coefficients outside the specified generated field. -/
theorem sharp (K : Subfield ℝ) [Countable K] (hr : 2 ≤ r) (hn : r ≤ n)
    (base : Draw (Fin n) (Fin r)) {v : NNReal} (hv : v ≠ 0) :
    ∀ᵐ w ∂smoothed base v,
      let T := Start.tensor w
      let F := generated K T
      let t := (Four.standard (by omega : 0 < r)).t
      IsLeast (lengths F T) (2*r-1) ∧
      ∀ g h a : Fin n, g ≠ h → Three.Success r t g h a T ∧ InField F r t g h a T := by
  have pos : 0 < r := by omega
  let C := Four.standard pos
  have hp (j : Fin (2*r-1)) : 0 < C.t j := by
    simp only [C, Four.standard]
    positivity
  have ht : Function.Injective C.t := by
    intro i j he
    simp only [C, Four.standard] at he
    have hden : (2 : ℝ) * r ≠ 0 := by positivity
    have eq := add_right_cancel ((div_left_inj' hden).mp he)
    exact Fin.ext (by exact_mod_cast eq)
  have all_reg := ae_all_iff.mpr
    (fun S : Start (Fin n) (Fin r) ↦ S.regular C hp base hv)
  filter_upwards [at_field_width K hr hn base hv, all_reg] with w good reg
  refine ⟨good.1, fun g h a hgh ↦ ⟨good.2 g h a hgh, ?_⟩⟩
  let S : Start (Fin n) (Fin r) := ⟨Fin.castLEEmb hn, g, h, hgh⟩
  have hs := reg S
  exact outputs_over S a (A := Start.factor w 0) (B := Start.factor w 1)
    (C := Start.factor w 2) rfl ht (standard_over pos _)
    (Four.over_generated _ K) hs.1 hs.2.2.hu hs.2.2.hU (good.2 g h a hgh)

end TensorFit.Three
