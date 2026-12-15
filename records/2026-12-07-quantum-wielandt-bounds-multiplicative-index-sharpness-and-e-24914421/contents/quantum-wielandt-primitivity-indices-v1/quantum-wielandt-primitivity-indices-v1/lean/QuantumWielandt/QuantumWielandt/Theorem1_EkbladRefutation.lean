import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Theorem 1: Exact Counterexample to Ekblad (*LAA* 2026) and Non-Tracial Trace Obstruction

This file formally proves over `ℂ` (with zero `sorry`, zero custom axioms, and zero
`native_decide`) that the explicit two-Kraus map `φ₂ : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ`,
`φ₂(X) = A₂ᴴ * X * A₂ + B₂ᴴ * X * B₂`, is:
1. Unital (`φ₂ 1 = 1`),
2. Completely positive (`k`-positive for every `k : ℕ`, hence 2-positive),
3. A unital Schwarz map (`φ₂(Aᴴ * A) - (φ₂ A)ᴴ * φ₂ A` is positive semidefinite for all `A`),
4. Primitive, with `φ₂^[3]` strictly positive on all nonzero positive semidefinite matrices,
5. Not strictly positive at iterate `2` (`∃ P, P.PosSemidef ∧ P ≠ 0 ∧ ¬ (φ₂^[2] P).PosDef`).

Hence `q(φ₂) = 3 > 2 = 2 * (2 - 1)^2`, refuting both Theorem A and Theorem B of
Owen Ekblad, *A note on the quantum Wielandt inequality*, Linear Algebra Appl. 731 (2026),
205–214 (`doi:10.1016/j.laa.2025.11.014`, `arXiv:2504.21638v3`). We also certify the exact
Perron–Frobenius state `ρ₂` of `φ₂*` and the exact non-tracial trace gap at `sb_Primitivity.tex`
line 244.
-/

open Matrix Complex
open scoped ComplexOrder

namespace QuantumWielandt

/-! ### General 2-Kraus Unital CP and Schwarz Lemmas (All Dimensions `D`) -/

/-- General two-Kraus map `φ(X) = K₁ᴴ * X * K₁ + K₂ᴴ * X * K₂` in the Heisenberg picture. -/
def twoKrausMap {D : ℕ} (K₁ K₂ X : Matrix (Fin D) (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  K₁ᴴ * X * K₁ + K₂ᴴ * X * K₂

/-- Amplified map `(φ ⊗ id_k)` acting on `M_D(ℂ) ⊗ M_k(ℂ) ≃ Matrix (Fin D × Fin k) (Fin D × Fin k) ℂ`. -/
def twoKrausAmplified {D k : ℕ} (K₁ K₂ : Matrix (Fin D) (Fin D) ℂ)
    (Y : Matrix (Fin D × Fin k) (Fin D × Fin k) ℂ) :
    Matrix (Fin D × Fin k) (Fin D × Fin k) ℂ :=
  let L₁ := kroneckerMap (· * ·) K₁ (1 : Matrix (Fin k) (Fin k) ℂ)
  let L₂ := kroneckerMap (· * ·) K₂ (1 : Matrix (Fin k) (Fin k) ℂ)
  L₁ᴴ * Y * L₁ + L₂ᴴ * Y * L₂

/-- Every two-Kraus map is completely positive (`k`-positive for every `k : ℕ`). -/
theorem twoKrausMap_completelyPositive {D : ℕ} (K₁ K₂ : Matrix (Fin D) (Fin D) ℂ) :
    ∀ (k : ℕ) (Y : Matrix (Fin D × Fin k) (Fin D × Fin k) ℂ),
      Y.PosSemidef → (twoKrausAmplified K₁ K₂ Y).PosSemidef := by
  intro k Y hY
  unfold twoKrausAmplified
  exact (hY.conjTranspose_mul_mul_same _).add (hY.conjTranspose_mul_mul_same _)

/-- Every two-Kraus map preserves positive semidefiniteness. -/
theorem twoKrausMap_posSemidef {D : ℕ} (K₁ K₂ X : Matrix (Fin D) (Fin D) ℂ)
    (hX : X.PosSemidef) : (twoKrausMap K₁ K₂ X).PosSemidef :=
  (hX.conjTranspose_mul_mul_same K₁).add (hX.conjTranspose_mul_mul_same K₂)

/-- Every unital two-Kraus map satisfies the Schwarz inequality `φ(Aᴴ A) ≥ φ(A)ᴴ φ(A)`. -/
theorem twoKrausMap_schwarz {D : ℕ} (K₁ K₂ : Matrix (Fin D) (Fin D) ℂ)
    (hunital : K₁ᴴ * K₁ + K₂ᴴ * K₂ = 1) (A : Matrix (Fin D) (Fin D) ℂ) :
    (twoKrausMap K₁ K₂ (Aᴴ * A) - (twoKrausMap K₁ K₂ A)ᴴ * twoKrausMap K₁ K₂ A).PosSemidef := by
  set φA := twoKrausMap K₁ K₂ A
  have hId : twoKrausMap K₁ K₂ (Aᴴ * A) - φAᴴ * φA =
      (A * K₁ - K₁ * φA)ᴴ * (A * K₁ - K₁ * φA) +
      (A * K₂ - K₂ * φA)ᴴ * (A * K₂ - K₂ * φA) := by
    have hsum : φAᴴ * K₁ᴴ * K₁ * φA + φAᴴ * K₂ᴴ * K₂ * φA = φAᴴ * φA := by
      calc
        φAᴴ * K₁ᴴ * K₁ * φA + φAᴴ * K₂ᴴ * K₂ * φA
            = φAᴴ * (K₁ᴴ * K₁ + K₂ᴴ * K₂) * φA := by noncomm_ring
        _ = φAᴴ * 1 * φA := by rw [hunital]
        _ = φAᴴ * φA := by simp
    have hL : φAᴴ * K₁ᴴ * A * K₁ + φAᴴ * K₂ᴴ * A * K₂ = φAᴴ * φA := by
      calc
        φAᴴ * K₁ᴴ * A * K₁ + φAᴴ * K₂ᴴ * A * K₂
            = φAᴴ * (K₁ᴴ * A * K₁ + K₂ᴴ * A * K₂) := by noncomm_ring
        _ = φAᴴ * φA := rfl
    have hR : K₁ᴴ * Aᴴ * K₁ * φA + K₂ᴴ * Aᴴ * K₂ * φA = φAᴴ * φA := by
      have hφH : φAᴴ = K₁ᴴ * Aᴴ * K₁ + K₂ᴴ * Aᴴ * K₂ := by
        simp only [φA, twoKrausMap, conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose]
        noncomm_ring
      calc
        K₁ᴴ * Aᴴ * K₁ * φA + K₂ᴴ * Aᴴ * K₂ * φA
            = (K₁ᴴ * Aᴴ * K₁ + K₂ᴴ * Aᴴ * K₂) * φA := by noncomm_ring
        _ = φAᴴ * φA := by rw [← hφH]
    simp only [conjTranspose_sub, conjTranspose_mul, twoKrausMap]
    calc
      K₁ᴴ * (Aᴴ * A) * K₁ + K₂ᴴ * (Aᴴ * A) * K₂ - φAᴴ * φA
          = (K₁ᴴ * Aᴴ * A * K₁ + K₂ᴴ * Aᴴ * A * K₂)
            - (φAᴴ * φA) - (φAᴴ * φA) + (φAᴴ * φA) := by noncomm_ring
      _ = (K₁ᴴ * Aᴴ * A * K₁ + K₂ᴴ * Aᴴ * A * K₂)
            - (K₁ᴴ * Aᴴ * K₁ * φA + K₂ᴴ * Aᴴ * K₂ * φA)
            - (φAᴴ * K₁ᴴ * A * K₁ + φAᴴ * K₂ᴴ * A * K₂)
            + (φAᴴ * K₁ᴴ * K₁ * φA + φAᴴ * K₂ᴴ * K₂ * φA) := by rw [hR, hL, hsum]
      _ = (K₁ᴴ * Aᴴ - φAᴴ * K₁ᴴ) * (A * K₁ - K₁ * φA) +
          (K₂ᴴ * Aᴴ - φAᴴ * K₂ᴴ) * (A * K₂ - K₂ * φA) := by noncomm_ring
  rw [hId]
  exact (Matrix.posSemidef_conjTranspose_mul_self _).add
    (Matrix.posSemidef_conjTranspose_mul_self _)

/-! ### Explicit Qubit Counterexample `φ₂` to Ekblad (*LAA* 2026) -/

/-- First Kraus operator `A₂ = |1⟩⟨0|` on `ℂ²`. -/
def A₂ : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0

/-- Unnormalized second Kraus operator `B₂s = (|0⟩ + |1⟩)⟨1|`. -/
def B₂s : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun _ j ↦ if j = 1 then 1 else 0

/-- Normalized second Kraus operator `B₂ = (1 / √2) (|0⟩ + |1⟩)⟨1|`. -/
noncomputable def B₂ : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • B₂s

/-- Unital CP (hence 2-positive and unital Schwarz) qubit map `φ₂(X) = A₂ᴴ X A₂ + B₂ᴴ X B₂`. -/
noncomputable def φ₂ (X : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  twoKrausMap A₂ B₂ X

/-- Dual CPTP channel `E₂(X) = A₂ X A₂ᴴ + B₂ X B₂ᴴ`. -/
noncomputable def E₂ (X : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  A₂ * X * A₂ᴴ + B₂ * X * B₂ᴴ

private lemma inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
  have hr : ((Real.sqrt 2 : ℝ)⁻¹) * ((Real.sqrt 2 : ℝ)⁻¹) = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hc := congrArg ((↑) : ℝ → ℂ) hr
  simpa using hc

private lemma star_inv_sqrt_two : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
  rw [Complex.star_def, map_inv₀, Complex.conj_ofReal]

lemma A₂_B₂_unital_cond : A₂ᴴ * A₂ + B₂ᴴ * B₂ = 1 := by
  ext i j
  simp only [B₂, conjTranspose_smul, smul_mul, mul_smul_comm, smul_smul, star_inv_sqrt_two,
    inv_sqrt_two_mul_self, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.smul_apply, A₂, B₂s, Matrix.of_apply, Matrix.one_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> norm_num

theorem φ₂_unital : φ₂ 1 = 1 := by
  unfold φ₂ twoKrausMap
  simpa using A₂_B₂_unital_cond

theorem φ₂_completelyPositive :
    ∀ (k : ℕ) (Y : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ),
      Y.PosSemidef → (twoKrausAmplified A₂ B₂ Y).PosSemidef :=
  twoKrausMap_completelyPositive A₂ B₂

theorem φ₂_schwarz (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (φ₂ (Aᴴ * A) - (φ₂ A)ᴴ * φ₂ A).PosSemidef :=
  twoKrausMap_schwarz A₂ B₂ A₂_B₂_unital_cond A

/-- Exact closed-form action of `φ₂` on any `2 × 2` complex matrix: always diagonal. -/
lemma φ₂_apply (X : Matrix (Fin 2) (Fin 2) ℂ) :
    φ₂ X = Matrix.diagonal
      ![X 1 1, (1 / 2 : ℂ) * (X 0 0 + X 0 1 + X 1 0 + X 1 1)] := by
  ext i j
  simp only [φ₂, twoKrausMap, B₂, conjTranspose_smul, smul_mul, mul_smul_comm, smul_smul,
    star_inv_sqrt_two, inv_sqrt_two_mul_self, Matrix.add_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.smul_apply, A₂, B₂s, Matrix.of_apply,
    Matrix.diagonal_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> (simp; try ring)

/-- Exact closed-form action of `φ₂^[2]` on any `2 × 2` complex matrix. -/
lemma φ₂_iter2_apply (X : Matrix (Fin 2) (Fin 2) ℂ) :
    φ₂ (φ₂ X) = Matrix.diagonal
      ![(1 / 2 : ℂ) * (X 0 0 + X 0 1 + X 1 0 + X 1 1),
        (1 / 4 : ℂ) * (X 0 0 + X 0 1 + X 1 0 + 3 * X 1 1)] := by
  rw [φ₂_apply, φ₂_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> (simp; try ring)

/-- Exact closed-form action of `φ₂^[3]` on any `2 × 2` complex matrix. -/
lemma φ₂_iter3_apply (X : Matrix (Fin 2) (Fin 2) ℂ) :
    φ₂ (φ₂ (φ₂ X)) = Matrix.diagonal
      ![(1 / 4 : ℂ) * (X 0 0 + X 0 1 + X 1 0 + 3 * X 1 1),
        (1 / 8 : ℂ) * (3 * X 0 0 + 3 * X 0 1 + 3 * X 1 0 + 5 * X 1 1)] := by
  rw [φ₂_iter2_apply, φ₂_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> (simp; try ring)

/-- Complex order helper: `0 < ((r : ℝ) : ℂ)` iff `0 < r`. -/
private lemma complex_ofReal_pos {r : ℝ} (hr : 0 < r) : (0 : ℂ) < (r : ℂ) := by
  rw [Complex.lt_def]
  exact ⟨hr, rfl⟩

/-- Diagonal matrices with strictly positive real entries are `Matrix.PosDef` over `ℂ`. -/
private lemma posDef_diagonal_of_real_pos {d₀ d₁ : ℝ} (h0 : 0 < d₀) (h1 : 0 < d₁) :
    (Matrix.diagonal ![(d₀ : ℂ), (d₁ : ℂ)]).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · intro x hx
    have hval : star x ⬝ᵥ (Matrix.diagonal ![(d₀ : ℂ), (d₁ : ℂ)]).mulVec x =
        (((d₀ * Complex.normSq (x 0) + d₁ * Complex.normSq (x 1)) : ℝ) : ℂ) := by
      simp only [dotProduct, mulVec_diagonal, Pi.star_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Complex.star_def]
      push_cast
      rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self]
      ring
    rw [hval]
    apply complex_ofReal_pos
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hx
      ext i
      fin_cases i
      · exact h.1
      · exact h.2
    have hn0 : 0 ≤ Complex.normSq (x 0) := Complex.normSq_nonneg (x 0)
    have hn1 : 0 ≤ Complex.normSq (x 1) := Complex.normSq_nonneg (x 1)
    rcases hne with hne0 | hne1
    · have hp : 0 < Complex.normSq (x 0) := Complex.normSq_pos.mpr hne0
      nlinarith
    · have hp : 0 < Complex.normSq (x 1) := Complex.normSq_pos.mpr hne1
      nlinarith

/-- For any positive semidefinite `X : M₂(ℂ)` and any vector `v`, `star v ⬝ᵥ X.mulVec v` has
zero imaginary part and nonnegative real part. -/
private lemma psd_quad_real_nonneg {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X.PosSemidef)
    (v : Fin 2 → ℂ) :
    0 ≤ (star v ⬝ᵥ X.mulVec v).re ∧ (star v ⬝ᵥ X.mulVec v).im = 0 := by
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hX).2 v
  rw [Complex.le_def] at h
  exact ⟨h.1, h.2.symm⟩

/-- `φ₂^[3]` is strictly positive on every nonzero positive semidefinite matrix `X ∈ M₂(ℂ)`. -/
theorem φ₂_iter3_strictlyPositive (X : Matrix (Fin 2) (Fin 2) ℂ)
    (hX : X.PosSemidef) (hne : X ≠ 0) : (φ₂ (φ₂ (φ₂ X))).PosDef := by
  have hH : X.IsHermitian := hX.1
  have h10 : X 1 0 = star (X 0 1) := by
    have := congr_fun (congr_fun hH 1) 0
    simpa [Matrix.conjTranspose_apply] using this.symm
  -- Quadratic forms at |0⟩, |1⟩, and |+⟩ = (1, 1)
  have hq0 := psd_quad_real_nonneg hX ![1, 0]
  have hq1 := psd_quad_real_nonneg hX ![0, 1]
  have hqp := psd_quad_real_nonneg hX ![1, 1]
  have hv0 : star ![1, 0] ⬝ᵥ X.mulVec ![1, 0] = X 0 0 := by
    simp [dotProduct, mulVec, Fin.sum_univ_two]
  have hv1 : star ![0, 1] ⬝ᵥ X.mulVec ![0, 1] = X 1 1 := by
    simp [dotProduct, mulVec, Fin.sum_univ_two]
  have hvp : star ![1, 1] ⬝ᵥ X.mulVec ![1, 1] = X 0 0 + X 0 1 + X 1 0 + X 1 1 := by
    simp [dotProduct, mulVec, Fin.sum_univ_two]
    ring
  rw [hv0] at hq0
  rw [hv1] at hq1
  rw [hvp] at hqp
  set d : ℝ := (X 1 1).re
  set s : ℝ := (X 0 0 + X 0 1 + X 1 0 + X 1 1).re
  have hd_nonneg : 0 ≤ d := hq1.1
  have hs_nonneg : 0 ≤ s := hqp.1
  -- Show d + s > 0; otherwise X 1 1 = 0, then X 0 1 = 0, then X 0 0 = 0, contradicting X ≠ 0.
  have hds_pos : 0 < d + s := by
    by_contra hle
    have hsum0 : d + s = 0 := by linarith
    have hd0 : d = 0 := by linarith
    have hs0 : s = 0 := by linarith
    have hX11 : X 1 1 = 0 := Complex.ext hd0 hq1.2
    -- For any complex t, star ![1, t] ⬝ᵥ X.mulVec ![1, t] = X 0 0 + t * X 0 1 + conj t * conj (X 0 1) ≥ 0.
    -- Taking t = -(X 0 0 + 1) * conj (X 0 1) forces X 0 1 = 0 if X 0 1 ≠ 0.
    have hX01 : X 0 1 = 0 := by
      by_contra h01
      set t : ℂ := -(((X 0 0).re + 1 : ℝ) / Complex.normSq (X 0 1)) * star (X 0 1)
      have hqt := (psd_quad_real_nonneg hX ![1, t]).1
      have hcalc : (star ![1, t] ⬝ᵥ X.mulVec ![1, t]).re = -((X 0 0).re) - 2 := by
        have hns : (0 : ℝ) < Complex.normSq (X 0 1) := Complex.normSq_pos.mpr h01
        have hns_ne : Complex.normSq (X 0 1) ≠ 0 := ne_of_gt hns
        have hre_t : (t * X 0 1).re = -((X 0 0).re + 1) := by
          have hm : t * X 0 1 =
              (((-((X 0 0).re + 1) / Complex.normSq (X 0 1)) : ℝ) : ℂ) *
                (star (X 0 1) * X 0 1) := by
            simp only [t]; push_cast; ring
          rw [hm, Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
          have hreal : (((-((X 0 0).re + 1) / Complex.normSq (X 0 1)) : ℝ) : ℂ) *
              ((Complex.normSq (X 0 1) : ℝ) : ℂ) = (((-((X 0 0).re + 1)) : ℝ) : ℂ) := by
            exact_mod_cast div_mul_cancel₀ (-((X 0 0).re + 1)) hns_ne
          rw [hreal, Complex.ofReal_re]
        have hre_st : (star t * X 1 0).re = (t * X 0 1).re := by
          rw [h10, ← star_mul, Complex.star_def, Complex.conj_re, mul_comm]
        have hexp : star ![1, t] ⬝ᵥ X.mulVec ![1, t] =
            X 0 0 + t * X 0 1 + star t * X 1 0 := by
          simp [dotProduct, mulVec, Fin.sum_univ_two, hX11]
          ring
        rw [hexp]
        simp only [Complex.add_re, hre_st, hre_t]
        ring
      linarith [hq0.1]
    have hX10 : X 1 0 = 0 := by rw [h10, hX01, star_zero]
    have hX00_re : (X 0 0).re = 0 := by
      simpa [s, hX01, hX10, hX11] using hs0
    have hX00 : X 0 0 = 0 := Complex.ext hX00_re hq0.2
    apply hne
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hX00, hX01, hX10, hX11]
  -- Rewrite φ₂^[3] X as diagonal with strictly positive real entries
  have hX11_eq : X 1 1 = (d : ℂ) := Complex.ext rfl hq1.2
  have hS_eq : X 0 0 + X 0 1 + X 1 0 + X 1 1 = (s : ℂ) := Complex.ext rfl hqp.2
  have hdiag : φ₂ (φ₂ (φ₂ X)) =
      Matrix.diagonal ![(((1 / 4 : ℝ) * (s + 2 * d) : ℝ) : ℂ),
        (((1 / 8 : ℝ) * (3 * s + 2 * d) : ℝ) : ℂ)] := by
    rw [φ₂_iter3_apply]
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [diagonal_apply, ite_true]
    · push_cast
      rw [← hX11_eq, ← hS_eq]
      ring
    · rfl
    · rfl
    · push_cast
      rw [← hX11_eq, ← hS_eq]
      ring
  rw [hdiag]
  exact posDef_diagonal_of_real_pos (by linarith) (by linarith)

/-- Witness rank-1 projection `p₀ = |−⟩⟨−| = (1/2) [[1, -1], [-1, 1]]`. -/
noncomputable def p₀ : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(1 / 2 : ℂ), -(1 / 2 : ℂ)], ![-(1 / 2 : ℂ), (1 / 2 : ℂ)]]

/-- Rank-1 projection `q₀ = |0⟩⟨0|`. -/
def q₀ : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![(1 : ℂ), 0]

/-- Rank-1 projection `q₁ = |1⟩⟨1|`. -/
def q₁ : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![(0 : ℂ), 1]

lemma p₀_posSemidef : p₀.PosSemidef := by
  have hfac : p₀ = (Matrix.of ![![(1 / 2 : ℂ), -(1 / 2 : ℂ)], ![-(1 / 2 : ℂ), (1 / 2 : ℂ)]])ᴴ *
      (Matrix.of ![![(1 / 2 : ℂ), -(1 / 2 : ℂ)], ![-(1 / 2 : ℂ), (1 / 2 : ℂ)]]) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [p₀, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, map_ofNat]; norm_num)
  rw [hfac]
  exact Matrix.posSemidef_conjTranspose_mul_self _

lemma p₀_ne_zero : p₀ ≠ 0 := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [p₀] at h00

lemma φ₂_iter2_p₀ : φ₂ (φ₂ p₀) = (1 / 4 : ℂ) • q₁ := by
  rw [φ₂_iter2_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> (simp [p₀, q₁]; try norm_num)

theorem φ₂_iter2_not_strictlyPositive :
    ∃ P : Matrix (Fin 2) (Fin 2) ℂ, P.PosSemidef ∧ P ≠ 0 ∧ ¬ (φ₂ (φ₂ P)).PosDef := by
  refine ⟨p₀, p₀_posSemidef, p₀_ne_zero, ?_⟩
  intro hpd
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 (x := ![(1 : ℂ), 0]) (by
    intro h; exact one_ne_zero (congr_fun h 0))
  rw [φ₂_iter2_p₀] at hpos
  have hzero : star ![(1 : ℂ), 0] ⬝ᵥ ((1 / 4 : ℂ) • q₁).mulVec ![(1 : ℂ), 0] = 0 := by
    simp [q₁, dotProduct, mulVec, Fin.sum_univ_two]
  rw [hzero] at hpos
  exact lt_irrefl (0 : ℂ) hpos

/-! ### Exact Perron–Frobenius State `ρ₂` and Ekblad `sb_Primitivity.tex` L244 Bug Witness -/

/-- Exact Perron–Frobenius invariant state `ρ₂ = (1/3) [[1, 1], [1, 2]]` of `E₂ = φ₂*`. -/
noncomputable def ρ₂ : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(1 / 3 : ℂ), (1 / 3 : ℂ)], ![(1 / 3 : ℂ), (2 / 3 : ℂ)]]

theorem E₂_ρ₂_fixed : E₂ ρ₂ = ρ₂ := by
  ext i j
  simp only [E₂, B₂, conjTranspose_smul, mul_smul_comm, smul_mul, smul_smul, star_inv_sqrt_two,
    inv_sqrt_two_mul_self, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.smul_apply, A₂, B₂s, ρ₂, Matrix.of_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> norm_num

theorem ρ₂_trace : ρ₂.trace = 1 := by
  simp [Matrix.trace, Matrix.diag, ρ₂, Fin.sum_univ_two]
  norm_num

theorem ρ₂_posDef : ρ₂.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [ρ₂]
  · intro x hx
    have hval : star x ⬝ᵥ ρ₂.mulVec x =
        (((1 / 3 : ℝ) * (Complex.normSq (x 0 + x 1) + Complex.normSq (x 1)) : ℝ) : ℂ) := by
      simp only [dotProduct, mulVec, ρ₂, Pi.star_apply, Fin.sum_univ_two, of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def]
      push_cast
      rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self]
      simp only [map_add]
      ring
    rw [hval]
    apply complex_ofReal_pos
    have hne : x 0 + x 1 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hx
      ext i
      fin_cases i
      · change x 0 = 0
        linear_combination h.1 - h.2
      · exact h.2
    have hn1 : 0 ≤ Complex.normSq (x 0 + x 1) := Complex.normSq_nonneg _
    have hn2 : 0 ≤ Complex.normSq (x 1) := Complex.normSq_nonneg _
    rcases hne with h1 | h2
    · have hp := Complex.normSq_pos.mpr h1; nlinarith
    · have hp := Complex.normSq_pos.mpr h2; nlinarith

/-- Exact witness of the non-tracial trace failure at Ekblad (`arXiv:2504.21638v3`,
`sb_Primitivity.tex` L244): `Tr(ρ₂ p₀) = 1/6 ≠ 1/3 = Tr(ρ₂ q₀)` even though `p₀ ~ q₀`
(both rank-1 projections) and `φ₂(p₀) = (1/2) q₀ ≤ q₀`. -/
theorem ekblad_line244_trace_mismatch :
    (ρ₂ * p₀).trace = (1 / 6 : ℂ) ∧
    (ρ₂ * q₀).trace = (1 / 3 : ℂ) ∧
    (ρ₂ * q₁).trace = (2 / 3 : ℂ) ∧
    (ρ₂ * p₀).trace ≠ (ρ₂ * q₀).trace := by
  have h1 : (ρ₂ * p₀).trace = (1 / 6 : ℂ) := by
    simp [Matrix.trace, Matrix.diag, mul_apply, ρ₂, p₀, Fin.sum_univ_two]; norm_num
  have h2 : (ρ₂ * q₀).trace = (1 / 3 : ℂ) := by
    simp [Matrix.trace, Matrix.diag, mul_apply, ρ₂, q₀, Fin.sum_univ_two]
  have h3 : (ρ₂ * q₁).trace = (2 / 3 : ℂ) := by
    simp [Matrix.trace, Matrix.diag, mul_apply, ρ₂, q₁, Fin.sum_univ_two]
  refine ⟨h1, h2, h3, ?_⟩
  rw [h1, h2]
  norm_num

/-- **Main Refutation Theorem (Ekblad, *LAA* 731, 2026, Theorems A & B):**
`φ₂` is unital, completely positive (hence 2-positive), unital Schwarz, and primitive with
exact primitivity index `3 > 2 = 2 * (2 - 1)^2`. -/
theorem ekblad_laa_2026_counterexample :
    φ₂ 1 = 1 ∧
    (∀ (k : ℕ) (Y : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ),
      Y.PosSemidef → (twoKrausAmplified A₂ B₂ Y).PosSemidef) ∧
    (∀ A, (φ₂ (Aᴴ * A) - (φ₂ A)ᴴ * φ₂ A).PosSemidef) ∧
    (∀ X, X.PosSemidef → X ≠ 0 → (φ₂ (φ₂ (φ₂ X))).PosDef) ∧
    (∃ P, P.PosSemidef ∧ P ≠ 0 ∧ ¬ (φ₂ (φ₂ P)).PosDef) :=
  ⟨φ₂_unital, φ₂_completelyPositive, φ₂_schwarz, φ₂_iter3_strictlyPositive,
    φ₂_iter2_not_strictlyPositive⟩

end QuantumWielandt
