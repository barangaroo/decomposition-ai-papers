import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Matrix.Basic
import T2DftDepth.Theorem3Identities
import Mathlib.Tactic

/-!
# Theorems 4 and 5: Exact 2-DFT Fidelity Ceiling (All `N ≥ 2`) and Exact 3-DFT Pure-State Universality (`N = 3, 4`)

Formalizes three complete end-to-end theorems with zero sorries:
1. **Theorem 4(a) (All `N ≥ 2`):** Sharp 2-DFT pure-state fidelity ceiling on
   `|ψ_*⟩ = (|0⟩ + |1⟩) / √2`:
   - `twoDft_fidelity_upper_bound`: `|⟨ψ_* | D₂ F_N D₁ F_N |0⟩|^2 ≤ 2 / (N sin(π / (2N)))^2`
     for all phase masks `D₁, D₂ ∈ 𝕋^N`.
   - `twoDft_fidelity_attained`: exact equality attained by explicit phase masks `D₁*, D₂* ∈ 𝕋^N`.
   - `twoDft_ceiling_eq_one_at_2` and `twoDft_ceiling_le_eight_ninths`: equals `1` at `N = 2` and
     is `≤ 8 / 9 < 1` for every `N ≥ 3`, proving `d_state(N, F_N) ≥ 3` for all `N ≥ 3`.
2. **Theorem 4(b) (End-to-End `d_state(3, F_3) = 3`):** Every unit vector `ψ ∈ ℂ^3` is prepared
   exactly as `ψ = D₃ F₃ D₂ F₃ D₁ F₃ |0⟩` for explicit phase masks `D₁, D₂, D₃ ∈ 𝕋^3`.
3. **Theorem 5 (New Extension, End-to-End `d_state(4, F_4) = 3`):** Every unit vector `ψ ∈ ℂ^4`
   is prepared exactly as `ψ = D₃ F₄ D₂ F₄ D₁ F₄ |0⟩` via the closed-form half-period sign mask
   `D₃† ψ = (|ψ₀|, |ψ₁|, -|ψ₂|, -|ψ₃|)` and single angle `η = (1/2) arccos(-r₀ r₂ / y²)`.
-/

namespace T2DftDepth

open Real Complex Matrix Finset

section DFTAndPhaseHelpers

/-- The `N × N` unitary DFT matrix `(F_N)_{j,k} = N^{-1/2} exp(-2πi j k / N)`. -/
noncomputable def dftMat (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j k ↦
    ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * (j.val : ℂ) * (k.val : ℂ) / (N : ℂ))

/-- The adjoint `F_N†` with entries `(F_N†)_{j,k} = N^{-1/2} exp(+2πi j k / N)`. -/
noncomputable def dftAdj (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j k ↦
    ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) * (k.val : ℂ) / (N : ℂ))

/-- Basis state `|0⟩ ∈ ℂ^N` for `N ≥ 1`. -/
def ketZero (N : ℕ) [NeZero N] : Fin N → ℂ :=
  fun j ↦ if j.val = 0 then 1 else 0

/-- Action of a diagonal phase mask `d : Fin N → ℂ` on a state vector. -/
def diagMulVec {N : ℕ} (d v : Fin N → ℂ) : Fin N → ℂ :=
  fun k ↦ d k * v k

/-- A unit-modulus phase aligning `w` to `v` whenever `‖w‖ = ‖v‖`. -/
noncomputable def matchPhase (w v : ℂ) : ℂ :=
  if v = 0 then 1 else w / v

lemma norm_matchPhase {w v : ℂ} (h : ‖w‖ = ‖v‖) : ‖matchPhase w v‖ = 1 := by
  unfold matchPhase
  split_ifs with hv
  · simp
  · rw [norm_div, h, div_self (norm_ne_zero_iff.mpr hv)]

lemma matchPhase_mul_self {w v : ℂ} (h : ‖w‖ = ‖v‖) :
    matchPhase w v * v = w := by
  unfold matchPhase
  split_ifs with hv
  · subst hv
    have hw : w = 0 := norm_eq_zero.mp (by simpa using h)
    simp [hw]
  · exact div_mul_cancel₀ w hv

/-- Exact formula for `F_N |0⟩`: every entry equals `1 / √N`. -/
lemma dftMat_mulVec_ketZero (N : ℕ) [NeZero N] (j : Fin N) :
    (dftMat N *ᵥ ketZero N) j = ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) := by
  simp only [Matrix.mulVec, dotProduct, dftMat, Matrix.of_apply, ketZero]
  rw [Finset.sum_eq_single (0 : Fin N)]
  · simp
  · intro k _ hk
    have hval : k.val ≠ 0 := fun h ↦ hk (Fin.ext h)
    simp [hval]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Exact formula for `F_N (D₁ F_N |0⟩)` for `N ≥ 1`. -/
lemma dft_diag_dft_ketZero (N : ℕ) [NeZero N] (d₁ : Fin N → ℂ) (k : Fin N) :
    (dftMat N *ᵥ diagMulVec d₁ (dftMat N *ᵥ ketZero N)) k =
      ((1 / (N : ℝ) : ℝ) : ℂ) *
        ∑ j : Fin N,
          Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (j.val : ℂ) / (N : ℂ)) * d₁ j := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne N))
  have hbase : diagMulVec d₁ (dftMat N *ᵥ ketZero N) =
      fun j ↦ d₁ j * ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) := by
    ext j; simp only [diagMulVec, dftMat_mulVec_ketZero]
  rw [hbase]
  simp only [Matrix.mulVec, dotProduct, dftMat, Matrix.of_apply]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hsq : ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) =
      ((1 / (N : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    rw [one_div_mul_one_div, Real.mul_self_sqrt hNpos.le]
  calc
    ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (j.val : ℂ) / (N : ℂ)) *
        (d₁ j * ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ))
      = (((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ)) *
          (Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (j.val : ℂ) / (N : ℂ)) * d₁ j) := by
        ring
    _ = ((1 / (N : ℝ) : ℝ) : ℂ) *
          (Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (j.val : ℂ) / (N : ℂ)) * d₁ j) := by
        rw [hsq]

/-- Euler identities for `exp(i x) ± exp(-i x)`. -/
lemma exp_I_mul_add_exp_neg (x : ℝ) :
    Complex.exp (Complex.I * x) + Complex.exp (-(Complex.I * x)) = ((2 * Real.cos x : ℝ) : ℂ) := by
  have h1 : Complex.I * (x : ℂ) = (x : ℂ) * Complex.I := mul_comm _ _
  have h2 : -(Complex.I * (x : ℂ)) = ((-x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h2, h1, Complex.exp_mul_I, Complex.exp_mul_I]
  simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_cos]
  ring

lemma exp_I_mul_sub_exp_neg (x : ℝ) :
    Complex.exp (Complex.I * x) - Complex.exp (-(Complex.I * x)) =
      Complex.I * ((2 * Real.sin x : ℝ) : ℂ) := by
  have h1 : Complex.I * (x : ℂ) = (x : ℂ) * Complex.I := mul_comm _ _
  have h2 : -(Complex.I * (x : ℂ)) = ((-x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h2, h1, Complex.exp_mul_I, Complex.exp_mul_I]
  simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_sin]
  ring

end DFTAndPhaseHelpers

section Theorem4aTwoDftCeiling

/-- Helper: `‖1 + exp (i θ)‖ = 2 * |cos (θ / 2)|` for any real angle `θ`. -/
lemma norm_one_add_exp_I_mul (θ : ℝ) :
    ‖(1 : ℂ) + Complex.exp (Complex.I * θ)‖ = 2 * |Real.cos (θ / 2)| := by
  have hfac : (1 : ℂ) + Complex.exp (Complex.I * θ) =
      Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) +
          Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ)))) := by
    rw [mul_add, ← Complex.exp_add, ← Complex.exp_add]
    have h1 : Complex.I * ((θ / 2 : ℝ) : ℂ) + Complex.I * ((θ / 2 : ℝ) : ℂ) =
        Complex.I * θ := by push_cast; ring
    have h2 : Complex.I * ((θ / 2 : ℝ) : ℂ) + -(Complex.I * ((θ / 2 : ℝ) : ℂ)) = 0 := by ring
    rw [h1, h2, Complex.exp_zero, add_comm]
  rw [hfac, exp_I_mul_add_exp_neg (θ / 2), norm_mul]
  have hunit : ‖Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  rw [hunit, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- **Theorem 4(a) (Upper Bound, All `N ≥ 2`):**
For every `N ≥ 2` and all phase masks `d₁, d₂ ∈ 𝕋^N`, the fidelity of `D₂ F_N D₁ F_N |0⟩`
with `|ψ_*⟩ = (|0⟩ + |1⟩) / √2` is at most `2 / (N sin(π / (2N)))^2`. -/
theorem twoDft_fidelity_upper_bound (N : ℕ) (hN : 2 ≤ N)
    (d₁ d₂ : Fin N → ℂ) (hd₁ : ∀ j, ‖d₁ j‖ = 1) (hd₂ : ∀ j, ‖d₂ j‖ = 1) :
    letI : NeZero N := ⟨by omega⟩
    let v := diagMulVec d₂ (dftMat N *ᵥ diagMulVec d₁ (dftMat N *ᵥ ketZero N))
    ‖(1 / Real.sqrt 2 : ℂ) * (v ⟨0, by omega⟩ + v ⟨1, by omega⟩)‖ ^ 2 ≤
      2 / ((N : ℝ) * Real.sin (Real.pi / (2 * (N : ℝ)))) ^ 2 := by
  have : NeZero N := ⟨by omega⟩
  intro v
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hsin_pos : 0 < Real.sin (Real.pi / (2 * (N : ℝ))) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · have h1 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have : Real.pi / (2 * (N : ℝ)) ≤ Real.pi / 4 :=
        div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
      linarith [Real.pi_pos]
  let idx0 : Fin N := ⟨0, by omega⟩
  let idx1 : Fin N := ⟨1, by omega⟩
  let w := dftMat N *ᵥ diagMulVec d₁ (dftMat N *ᵥ ketZero N)
  let s₀ : ℂ := ∑ j : Fin N, d₁ j
  let s₁ : ℂ := ∑ j : Fin N, Complex.exp (-2 * Real.pi * Complex.I * (j.val : ℂ) / (N : ℂ)) * d₁ j
  have hw0 : w idx0 = ((1 / (N : ℝ) : ℝ) : ℂ) * s₀ := by
    dsimp [w, s₀]
    rw [dft_diag_dft_ketZero]
    congr 1; apply Finset.sum_congr rfl; intro j _; simp [idx0]
  have hw1 : w idx1 = ((1 / (N : ℝ) : ℝ) : ℂ) * s₁ := by
    dsimp [w, s₁]
    rw [dft_diag_dft_ketZero]
    congr 1; apply Finset.sum_congr rfl; intro j _
    congr 2; simp only [idx1]; push_cast; ring
  have hv_le : ‖v idx0 + v idx1‖ ≤ (1 / (N : ℝ)) * (‖s₀‖ + ‖s₁‖) := by
    have htri : ‖v idx0 + v idx1‖ ≤ ‖v idx0‖ + ‖v idx1‖ := norm_add_le _ _
    have h0 : ‖v idx0‖ = (1 / (N : ℝ)) * ‖s₀‖ := by
      change ‖d₂ idx0 * w idx0‖ = (1 / (N : ℝ)) * ‖s₀‖
      rw [norm_mul, hd₂ idx0, one_mul, hw0, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
    have h1 : ‖v idx1‖ = (1 / (N : ℝ)) * ‖s₁‖ := by
      change ‖d₂ idx1 * w idx1‖ = (1 / (N : ℝ)) * ‖s₁‖
      rw [norm_mul, hd₂ idx1, one_mul, hw1, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
    linarith
  let a₀ : ℂ := if s₀ = 0 then 1 else starRingEnd ℂ s₀ / (‖s₀‖ : ℂ)
  let a₁ : ℂ := if s₁ = 0 then 1 else starRingEnd ℂ s₁ / (‖s₁‖ : ℂ)
  have ha0_norm : ‖a₀‖ = 1 := by
    dsimp [a₀]; split_ifs with h
    · simp
    · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr h)]
  have ha1_norm : ‖a₁‖ = 1 := by
    dsimp [a₁]; split_ifs with h
    · simp
    · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr h)]
  have ha0_mul : a₀ * s₀ = (‖s₀‖ : ℂ) := by
    dsimp [a₀]; split_ifs with h
    · simp [h]
    · have hn : (‖s₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
      rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      field_simp [hn]; push_cast; rfl
  have ha1_mul : a₁ * s₁ = (‖s₁‖ : ℂ) := by
    dsimp [a₁]; split_ifs with h
    · simp [h]
    · have hn : (‖s₁‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
      rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      field_simp [hn]; push_cast; rfl
  let u : ℂ := a₁ / a₀
  have hu_norm : ‖u‖ = 1 := by dsimp [u]; rw [norm_div, ha1_norm, ha0_norm, div_one]
  let δ : ℝ := Complex.arg u
  have hu_eq : u = Complex.exp (Complex.I * δ) := by
    have hpolar := Complex.norm_mul_exp_arg_mul_I u
    rw [hu_norm, Complex.ofReal_one, one_mul] at hpolar
    dsimp [δ]; rw [mul_comm Complex.I]; exact hpolar.symm
  have hs_sum : ‖s₀‖ + ‖s₁‖ ≤ 2 / Real.sin (Real.pi / (2 * (N : ℝ))) := by
    have heq : ((‖s₀‖ + ‖s₁‖ : ℝ) : ℂ) =
        ∑ j : Fin N, a₀ * d₁ j * (1 + u * Complex.exp (-2 * Real.pi * Complex.I * (j.val : ℂ) / (N : ℂ))) := by
      have ha0_ne : a₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [ha0_norm]; norm_num)
      push_cast
      rw [← ha0_mul, ← ha1_mul]
      dsimp [s₀, s₁]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      have hu_mul : a₀ * u = a₁ := mul_div_cancel₀ a₁ ha0_ne
      calc
        a₀ * d₁ j + a₁ * (Complex.exp (-2 * Real.pi * Complex.I * (j.val : ℂ) / (N : ℂ)) * d₁ j)
          = a₀ * d₁ j + (a₀ * u) * (Complex.exp (-2 * Real.pi * Complex.I * (j.val : ℂ) / (N : ℂ)) * d₁ j) := by
            rw [hu_mul]
        _ = a₀ * d₁ j * (1 + u * Complex.exp (-2 * Real.pi * Complex.I * (j.val : ℂ) / (N : ℂ))) := by ring
    have hnorm_le : ‖s₀‖ + ‖s₁‖ ≤
        ∑ j : Fin N, ‖a₀ * d₁ j * (1 + u * Complex.exp (-2 * Real.pi * Complex.I * (j.val : ℂ) / (N : ℂ)))‖ := by
      have h1 : ‖((‖s₀‖ + ‖s₁‖ : ℝ) : ℂ)‖ = ‖s₀‖ + ‖s₁‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [← h1, heq]
      exact norm_sum_le _ _
    have hterm_eq : ∀ j : Fin N,
        ‖a₀ * d₁ j * (1 + u * Complex.exp (-2 * Real.pi * Complex.I * (j.val : ℂ) / (N : ℂ)))‖ =
          2 * |Real.cos (-δ / 2 + Real.pi * (j.val : ℝ) / (N : ℝ))| := by
      intro j
      rw [norm_mul, norm_mul, ha0_norm, hd₁ j, one_mul, one_mul, hu_eq, ← Complex.exp_add]
      have harg : Complex.I * (δ : ℂ) + -2 * Real.pi * Complex.I * (j.val : ℂ) / (N : ℂ) =
          Complex.I * ((δ - 2 * Real.pi * (j.val : ℝ) / (N : ℝ) : ℝ) : ℂ) := by
        push_cast; ring
      rw [harg, norm_one_add_exp_I_mul]
      have hneg : (δ - 2 * Real.pi * (j.val : ℝ) / (N : ℝ)) / 2 =
          -(-δ / 2 + Real.pi * (j.val : ℝ) / (N : ℝ)) := by ring
      rw [hneg, Real.cos_neg]
    calc
      ‖s₀‖ + ‖s₁‖
        ≤ ∑ j : Fin N, ‖a₀ * d₁ j * (1 + u * Complex.exp (-2 * Real.pi * Complex.I * (j.val : ℂ) / (N : ℂ)))‖ :=
          hnorm_le
      _ = ∑ j : Fin N, 2 * |Real.cos (-δ / 2 + Real.pi * (j.val : ℝ) / (N : ℝ))| :=
          Finset.sum_congr rfl fun j _ ↦ hterm_eq j
      _ = 2 * ∑ j : Fin N, |Real.cos (-δ / 2 + Real.pi * (j.val : ℝ) / (N : ℝ))| := by
          rw [← Finset.mul_sum]
      _ ≤ 2 * (1 / Real.sin (Real.pi / (2 * (N : ℝ)))) :=
          mul_le_mul_of_nonneg_left (sum_abs_cos_le N hN (-δ / 2)) (by norm_num)
      _ = 2 / Real.sin (Real.pi / (2 * (N : ℝ))) := by ring
  have hfid_norm : ‖(1 / Real.sqrt 2 : ℂ) * (v idx0 + v idx1)‖ ≤
      Real.sqrt 2 / ((N : ℝ) * Real.sin (Real.pi / (2 * (N : ℝ)))) := by
    have hnorm_c : ‖(1 / Real.sqrt 2 : ℂ)‖ = 1 / Real.sqrt 2 := by
      rw [show (1 / Real.sqrt 2 : ℂ) = ((1 / Real.sqrt 2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [norm_mul, hnorm_c]
    have hstep1 : (1 / Real.sqrt 2) * ‖v idx0 + v idx1‖ ≤
        (1 / Real.sqrt 2) * ((1 / (N : ℝ)) * (2 / Real.sin (Real.pi / (2 * (N : ℝ))))) := by
      have hprod : (1 / (N : ℝ)) * (‖s₀‖ + ‖s₁‖) ≤
          (1 / (N : ℝ)) * (2 / Real.sin (Real.pi / (2 * (N : ℝ)))) :=
        mul_le_mul_of_nonneg_left hs_sum (by positivity)
      exact mul_le_mul_of_nonneg_left (le_trans hv_le hprod) (by positivity)
    have hsimp : (1 / Real.sqrt 2) * ((1 / (N : ℝ)) * (2 / Real.sin (Real.pi / (2 * (N : ℝ))))) =
        Real.sqrt 2 / ((N : ℝ) * Real.sin (Real.pi / (2 * (N : ℝ)))) := by
      have hs2_ne : Real.sqrt 2 ≠ 0 := by positivity
      field_simp [hs2_ne, hNpos.ne', hsin_pos.ne']
      rw [Real.sq_sqrt (by norm_num)]
    linarith
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hfid_norm 2
  rw [div_pow, Real.sq_sqrt (by norm_num)] at hsq
  exact hsq

/-- Helper: exact complex geometric sum `∑_{j=0}^{N-1} exp(i (α* + π j / N)) = 1 / sin(π / (2N))`
at `α* = -π/2 + π/(2N)`. -/
lemma sum_exp_optimal_phase (N : ℕ) (hN : 2 ≤ N) :
    let αstar : ℝ := -Real.pi / 2 + Real.pi / (2 * (N : ℝ))
    ∑ j : Fin N, Complex.exp (Complex.I * ((αstar + Real.pi * (j.val : ℝ) / (N : ℝ) : ℝ) : ℂ)) =
      ((1 / Real.sin (Real.pi / (2 * (N : ℝ))) : ℝ) : ℂ) := by
  intro αstar
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  apply Complex.ext
  · simp only [Complex.re_sum, Complex.ofReal_re]
    have hre : ∀ j : Fin N,
        (Complex.exp (Complex.I * ((αstar + Real.pi * (j.val : ℝ) / (N : ℝ) : ℝ) : ℂ))).re =
          Real.cos (αstar + Real.pi * (j.val : ℝ) / (N : ℝ)) := by
      intro j
      rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
    simp_rw [hre]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ Real.cos (αstar + Real.pi * (k : ℝ) / (N : ℝ))) N,
      sum_cos_arith N (by omega) αstar]
    have hzero : αstar + Real.pi / 2 - Real.pi / (2 * (N : ℝ)) = 0 := by dsimp [αstar]; ring
    rw [hzero, Real.cos_zero]
  · simp only [Complex.im_sum, Complex.ofReal_im]
    have him : ∀ j : Fin N,
        (Complex.exp (Complex.I * ((αstar + Real.pi * (j.val : ℝ) / (N : ℝ) : ℝ) : ℂ))).im =
          Real.sin (αstar + Real.pi * (j.val : ℝ) / (N : ℝ)) := by
      intro j
      rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
    simp_rw [him]
    let rev : Fin N ≃ Fin N := Fin.revPerm
    have hsymm : ∀ j : Fin N,
        Real.sin (αstar + Real.pi * ((rev j).val : ℝ) / (N : ℝ)) =
          -Real.sin (αstar + Real.pi * (j.val : ℝ) / (N : ℝ)) := by
      intro j
      have hrev_nat : (rev j).val = N - 1 - j.val := by
        change (Fin.rev j).val = N - 1 - j.val
        rw [Fin.val_rev]; omega
      have hrev : ((rev j).val : ℝ) = (N : ℝ) - 1 - (j.val : ℝ) := by
        have hle : j.val ≤ N - 1 := by omega
        have h1 : 1 ≤ N := by omega
        rw [hrev_nat, Nat.cast_sub hle, Nat.cast_sub h1, Nat.cast_one]
      have harg : αstar + Real.pi * ((rev j).val : ℝ) / (N : ℝ) =
          -(αstar + Real.pi * (j.val : ℝ) / (N : ℝ)) := by
        rw [hrev]; dsimp [αstar]; field_simp [hNpos.ne']; ring
      rw [harg, Real.sin_neg]
    have hsum_eq :
        ∑ j : Fin N, Real.sin (αstar + Real.pi * (j.val : ℝ) / (N : ℝ)) =
          -∑ j : Fin N, Real.sin (αstar + Real.pi * (j.val : ℝ) / (N : ℝ)) := by
      calc ∑ j : Fin N, Real.sin (αstar + Real.pi * (j.val : ℝ) / (N : ℝ))
          = ∑ j : Fin N, Real.sin (αstar + Real.pi * ((rev j).val : ℝ) / (N : ℝ)) :=
            (Fintype.sum_equiv rev _ _ (fun _ ↦ rfl)).symm
        _ = ∑ j : Fin N, (-Real.sin (αstar + Real.pi * (j.val : ℝ) / (N : ℝ))) :=
            Finset.sum_congr rfl fun j _ ↦ hsymm j
        _ = -∑ j : Fin N, Real.sin (αstar + Real.pi * (j.val : ℝ) / (N : ℝ)) := by
            rw [Finset.sum_neg_distrib]
    linarith

/-- **Theorem 4(a) (Exact Attainment, All `N ≥ 2`):**
Explicit phase masks `d₁*, d₂* ∈ 𝕋^N` attain fidelity `2 / (N sin(π / (2N)))^2` on `|ψ_*⟩`. -/
theorem twoDft_fidelity_attained (N : ℕ) (hN : 2 ≤ N) :
    letI : NeZero N := ⟨by omega⟩
    let αstar : ℝ := -Real.pi / 2 + Real.pi / (2 * (N : ℝ))
    let d₁ : Fin N → ℂ := fun j ↦
      Complex.exp (Complex.I * ((αstar + Real.pi * (j.val : ℝ) / (N : ℝ) : ℝ) : ℂ))
    let d₂ : Fin N → ℂ := fun k ↦
      if k.val = 1 then Complex.exp (Complex.I * ((-2 * αstar : ℝ) : ℂ)) else 1
    (∀ j, ‖d₁ j‖ = 1) ∧ (∀ k, ‖d₂ k‖ = 1) ∧
      let v := diagMulVec d₂ (dftMat N *ᵥ diagMulVec d₁ (dftMat N *ᵥ ketZero N))
      ‖(1 / Real.sqrt 2 : ℂ) * (v ⟨0, by omega⟩ + v ⟨1, by omega⟩)‖ ^ 2 =
        2 / ((N : ℝ) * Real.sin (Real.pi / (2 * (N : ℝ)))) ^ 2 := by
  have : NeZero N := ⟨by omega⟩
  intro αstar d₁ d₂
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hsin_pos : 0 < Real.sin (Real.pi / (2 * (N : ℝ))) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · have h1 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have : Real.pi / (2 * (N : ℝ)) ≤ Real.pi / 4 :=
        div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
      linarith [Real.pi_pos]
  refine ⟨?_, ?_, ?_⟩
  · intro j
    dsimp [d₁]
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  · intro k
    dsimp [d₂]
    split_ifs
    · rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    · simp
  · intro v
    have hsum0 : ∑ j : Fin N, d₁ j = ((1 / Real.sin (Real.pi / (2 * (N : ℝ))) : ℝ) : ℂ) :=
      sum_exp_optimal_phase N hN
    have hv0 : v ⟨0, by omega⟩ = ((1 / ((N : ℝ) * Real.sin (Real.pi / (2 * (N : ℝ)))) : ℝ) : ℂ) := by
      dsimp [v, diagMulVec, d₂]
      rw [one_mul, dft_diag_dft_ketZero]
      have hsimp : (∑ j : Fin N,
          Complex.exp (-2 * Real.pi * Complex.I * ((0 : ℕ) : ℂ) * (j.val : ℂ) / (N : ℂ)) * d₁ j) =
          ∑ j : Fin N, d₁ j := by
        apply Finset.sum_congr rfl; intro j _; simp
      change ((1 / (N : ℝ) : ℝ) : ℂ) *
          (∑ j : Fin N,
            Complex.exp (-2 * Real.pi * Complex.I * ((0 : ℕ) : ℂ) * (j.val : ℂ) / (N : ℂ)) * d₁ j) = _
      rw [hsimp, hsum0, ← Complex.ofReal_mul]
      congr 1; ring
    have hv1 : v ⟨1, by omega⟩ = ((1 / ((N : ℝ) * Real.sin (Real.pi / (2 * (N : ℝ)))) : ℝ) : ℂ) := by
      dsimp [v, diagMulVec, d₂]
      rw [dft_diag_dft_ketZero]
      have hfactor : ∀ j : Fin N,
          Complex.exp (Complex.I * ((-2 * αstar : ℝ) : ℂ)) *
            (Complex.exp (-2 * Real.pi * Complex.I * (1 : ℂ) * (j.val : ℂ) / (N : ℂ)) * d₁ j) =
          starRingEnd ℂ (d₁ j) := by
        intro j
        dsimp [d₁]
        rw [← mul_assoc, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_conj]
        congr 1
        simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
        push_cast; field_simp [hNpos.ne']; ring
      have hsum1 :
          Complex.exp (Complex.I * ((-2 * αstar : ℝ) : ℂ)) *
            ∑ j : Fin N, Complex.exp (-2 * Real.pi * Complex.I * (1 : ℂ) * (j.val : ℂ) / (N : ℂ)) * d₁ j =
          ((1 / Real.sin (Real.pi / (2 * (N : ℝ))) : ℝ) : ℂ) := by
        rw [Finset.mul_sum]
        calc ∑ j : Fin N, Complex.exp (Complex.I * ((-2 * αstar : ℝ) : ℂ)) *
                (Complex.exp (-2 * Real.pi * Complex.I * (1 : ℂ) * (j.val : ℂ) / (N : ℂ)) * d₁ j)
            = ∑ j : Fin N, starRingEnd ℂ (d₁ j) := Finset.sum_congr rfl fun j _ ↦ hfactor j
          _ = starRingEnd ℂ (∑ j : Fin N, d₁ j) := (map_sum (starRingEnd ℂ) _ _).symm
          _ = starRingEnd ℂ ((1 / Real.sin (Real.pi / (2 * (N : ℝ))) : ℝ) : ℂ) := by rw [hsum0]
          _ = ((1 / Real.sin (Real.pi / (2 * (N : ℝ))) : ℝ) : ℂ) := Complex.conj_ofReal _
      simp only [Nat.cast_one]
      calc Complex.exp (Complex.I * ((-2 * αstar : ℝ) : ℂ)) *
            (((1 / (N : ℝ) : ℝ) : ℂ) *
              ∑ j : Fin N, Complex.exp (-2 * Real.pi * Complex.I * 1 * (j.val : ℂ) / (N : ℂ)) * d₁ j)
          = ((1 / (N : ℝ) : ℝ) : ℂ) *
              (Complex.exp (Complex.I * ((-2 * αstar : ℝ) : ℂ)) *
                ∑ j : Fin N, Complex.exp (-2 * Real.pi * Complex.I * 1 * (j.val : ℂ) / (N : ℂ)) * d₁ j) := by
            ring
        _ = ((1 / (N : ℝ) : ℝ) : ℂ) * ((1 / Real.sin (Real.pi / (2 * (N : ℝ))) : ℝ) : ℂ) := by
            rw [hsum1]
        _ = ((1 / ((N : ℝ) * Real.sin (Real.pi / (2 * (N : ℝ)))) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul]; congr 1; ring
    rw [hv0, hv1]
    have hcomb : (1 / Real.sqrt 2 : ℂ) *
        (((1 / ((N : ℝ) * Real.sin (Real.pi / (2 * (N : ℝ)))) : ℝ) : ℂ) +
          ((1 / ((N : ℝ) * Real.sin (Real.pi / (2 * (N : ℝ)))) : ℝ) : ℂ)) =
        ((Real.sqrt 2 / ((N : ℝ) * Real.sin (Real.pi / (2 * (N : ℝ)))) : ℝ) : ℂ) := by
      have hs2_ne : Real.sqrt 2 ≠ 0 := by positivity
      rw [show (1 / Real.sqrt 2 : ℂ) = ((1 / Real.sqrt 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_add, ← Complex.ofReal_mul]
      congr 1
      field_simp [hs2_ne, hNpos.ne', hsin_pos.ne']
      rw [Real.sq_sqrt (by norm_num)]
      ring
    rw [hcomb, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
      div_pow, Real.sq_sqrt (by norm_num)]

/-- At `N = 2`, the 2-DFT fidelity ceiling equals `1`. -/
theorem twoDft_ceiling_eq_one_at_2 :
    2 / ((2 : ℝ) * Real.sin (Real.pi / (2 * (2 : ℝ)))) ^ 2 = 1 := by
  have harg : Real.pi / (2 * (2 : ℝ)) = Real.pi / 4 := by ring
  rw [harg, Real.sin_pi_div_four]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hden : ((2 : ℝ) * (Real.sqrt 2 / 2)) ^ 2 = 2 := by nlinarith only [hsq]
  rw [hden, div_self (by norm_num)]

/-- For EVERY `N ≥ 3`, the 2-DFT fidelity ceiling is at most `8 / 9 < 1`. -/
theorem twoDft_ceiling_le_eight_ninths (N : ℕ) (hN : 3 ≤ N) :
    2 / ((N : ℝ) * Real.sin (Real.pi / (2 * (N : ℝ)))) ^ 2 ≤ 8 / 9 := by
  have hge := N_mul_sin_pi_div_two_N_ge N hN
  have hsq : (9 : ℝ) / 4 ≤ ((N : ℝ) * Real.sin (Real.pi / (2 * (N : ℝ)))) ^ 2 := by
    nlinarith only [hge]
  have hpos : 0 < ((N : ℝ) * Real.sin (Real.pi / (2 * (N : ℝ)))) ^ 2 := by linarith
  rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 9)]
  linarith

/-- **Corollary (Theorem 4(a) Impossibility, All `N ≥ 3`):**
Two DFT layers cannot prepare `|ψ_*⟩ = (|0⟩ + |1⟩) / √2` for any `N ≥ 3`. -/
theorem twoDft_not_universal_ge_3 (N : ℕ) (hN : 3 ≤ N)
    (d₁ d₂ : Fin N → ℂ) (hd₁ : ∀ j, ‖d₁ j‖ = 1) (hd₂ : ∀ j, ‖d₂ j‖ = 1) :
    letI : NeZero N := ⟨by omega⟩
    let v := diagMulVec d₂ (dftMat N *ᵥ diagMulVec d₁ (dftMat N *ᵥ ketZero N))
    ¬ (v ⟨0, by omega⟩ = (1 / Real.sqrt 2 : ℂ) ∧ v ⟨1, by omega⟩ = (1 / Real.sqrt 2 : ℂ)) := by
  have : NeZero N := ⟨by omega⟩
  intro v ⟨h0, h1⟩
  have hub := twoDft_fidelity_upper_bound N (by omega) d₁ d₂ hd₁ hd₂
  have h89 := twoDft_ceiling_le_eight_ninths N hN
  have heval : ‖(1 / Real.sqrt 2 : ℂ) * (v ⟨0, by omega⟩ + v ⟨1, by omega⟩)‖ ^ 2 = 1 := by
    rw [h0, h1]
    have hprod : (1 / Real.sqrt 2 : ℂ) * ((1 / Real.sqrt 2 : ℂ) + (1 / Real.sqrt 2 : ℂ)) = 1 := by
      have hs2_ne : Real.sqrt 2 ≠ 0 := by positivity
      have : (1 / Real.sqrt 2 : ℂ) = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, ← Complex.ofReal_add, ← Complex.ofReal_mul]
      have hr : (1 / Real.sqrt 2) * (1 / Real.sqrt 2 + 1 / Real.sqrt 2) = 1 := by
        field_simp [hs2_ne]
        rw [Real.sq_sqrt (by norm_num)]; ring
      rw [hr, Complex.ofReal_one]
    rw [hprod, norm_one, one_pow]
  linarith

end Theorem4aTwoDftCeiling

section Theorem4bStateN3

/-- Primitive cube root of unity `ω₃ = exp(2πi / 3)`. -/
noncomputable def ω₃ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

lemma ω₃_pow_three : ω₃ ^ 3 = 1 := by
  dsimp [ω₃]
  rw [← Complex.exp_nat_mul]
  have h : ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

lemma ω₃_conj : starRingEnd ℂ ω₃ = ω₃ ^ 2 := by
  dsimp [ω₃]
  rw [← Complex.exp_conj, ← Complex.exp_nat_mul]
  have harg : (starRingEnd ℂ) (2 * Real.pi * Complex.I / 3) =
      ((2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 3) - 2 * Real.pi * Complex.I := by
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  rw [harg, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]

lemma ω₃_sum_zero : 1 + ω₃ + ω₃ ^ 2 = 0 := by
  have hfac : (ω₃ - 1) * (1 + ω₃ + ω₃ ^ 2) = 0 := by
    calc (ω₃ - 1) * (1 + ω₃ + ω₃ ^ 2) = ω₃ ^ 3 - 1 := by ring
      _ = 1 - 1 := by rw [ω₃_pow_three]
      _ = 0 := sub_self 1
  have hne : ω₃ - 1 ≠ 0 := by
    intro h
    have h1 : ω₃ = 1 := sub_eq_zero.mp h
    have him := congrArg Complex.im h1
    dsimp [ω₃] at him
    have hrew : (2 * Real.pi * Complex.I / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hrew, Complex.exp_ofReal_mul_I_im] at him
    have hpos : 0 < Real.sin (2 * Real.pi / 3) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    linarith
  exact (mul_eq_zero.mp hfac).resolve_left hne

lemma dftMat3_entry (j k : Fin 3) :
    dftMat 3 j k = ((1 / Real.sqrt 3 : ℝ) : ℂ) * (ω₃ ^ 2) ^ (j.val * k.val) := by
  dsimp [dftMat]
  congr 1
  have h1 : -2 * Real.pi * Complex.I * (j.val : ℂ) * (k.val : ℂ) / 3 =
      starRingEnd ℂ (((j.val * k.val : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 3)) := by
    simp only [map_mul, map_natCast, map_div₀, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  rw [h1, Complex.exp_conj, Complex.exp_nat_mul]
  change (starRingEnd ℂ) (ω₃ ^ (j.val * k.val)) = (ω₃ ^ 2) ^ (j.val * k.val)
  rw [map_pow, ω₃_conj]

lemma dftAdj3_entry (j k : Fin 3) :
    dftAdj 3 j k = ((1 / Real.sqrt 3 : ℝ) : ℂ) * ω₃ ^ (j.val * k.val) := by
  dsimp [dftAdj]
  congr 1
  have h1 : 2 * Real.pi * Complex.I * (j.val : ℂ) * (k.val : ℂ) / 3 =
      ((j.val * k.val : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 3) := by
    push_cast; ring
  rw [h1, Complex.exp_nat_mul]; rfl

lemma dftMat3_mul_dftAdj3 : dftMat 3 * dftAdj 3 = 1 := by
  have hsq3 : ((1 / Real.sqrt 3 : ℝ) : ℂ) * ((1 / Real.sqrt 3 : ℝ) : ℂ) = (1 / 3 : ℂ) := by
    rw [← Complex.ofReal_mul]
    have : (1 / Real.sqrt 3) * (1 / Real.sqrt 3) = 1 / 3 := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
    rw [this]; push_cast; rfl
  have h3 : ω₃ ^ 3 = 1 := ω₃_pow_three
  have hs : 1 + ω₃ + ω₃ ^ 2 = 0 := ω₃_sum_zero
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_three, dftMat3_entry, dftAdj3_entry, Matrix.one_apply]
  have hfac : ∀ k : Fin 3,
      ((1 / Real.sqrt 3 : ℝ) : ℂ) * (ω₃ ^ 2) ^ (i.val * k.val) *
        (((1 / Real.sqrt 3 : ℝ) : ℂ) * ω₃ ^ (k.val * j.val)) =
      (1 / 3 : ℂ) * ((ω₃ ^ 2) ^ (i.val * k.val) * ω₃ ^ (k.val * j.val)) := by
    intro k
    calc _ = (((1 / Real.sqrt 3 : ℝ) : ℂ) * ((1 / Real.sqrt 3 : ℝ) : ℂ)) *
            ((ω₃ ^ 2) ^ (i.val * k.val) * ω₃ ^ (k.val * j.val)) := by ring
      _ = _ := by rw [hsq3]
  simp_rw [hfac]
  fin_cases i <;> fin_cases j <;> simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
    mul_zero, zero_mul, mul_one, one_mul, pow_zero, pow_one]
  · simp; ring
  · simp; linear_combination (1 / 3 : ℂ) * hs
  · simp; linear_combination (1 / 3 : ℂ) * hs + (1 / 3 : ℂ) * ω₃ * h3
  · simp; linear_combination (1 / 3 : ℂ) * hs + (1 / 3 : ℂ) * ω₃ * h3
  · simp; linear_combination (1 / 3 : ℂ) * h3 + (1 / 3 : ℂ) * (ω₃ ^ 3 + 1) * h3
  · simp; linear_combination (1 / 3 : ℂ) * hs + (1 / 3 : ℂ) * ω₃ * h3 +
      (1 / 3 : ℂ) * ω₃ ^ 2 * (ω₃ ^ 3 + 1) * h3
  · simp; linear_combination (1 / 3 : ℂ) * hs + (1 / 3 : ℂ) * ω₃ * h3 +
      (1 / 3 : ℂ) * (ω₃ ^ 5 + ω₃ ^ 2) * h3
  · simp; linear_combination (1 / 3 : ℂ) * hs + (1 / 3 : ℂ) * ω₃ ^ 2 * h3 +
      (1 / 3 : ℂ) * (ω₃ ^ 7 + ω₃ ^ 4 + ω₃) * h3
  · simp; linear_combination (1 / 3 : ℂ) * (ω₃ ^ 3 + 1) * h3 +
      (1 / 3 : ℂ) * (ω₃ ^ 9 + ω₃ ^ 6 + ω₃ ^ 3 + 1) * h3

/-- **Theorem 4(b) (Exact Algebraic Discriminant Identity for `N = 3`):**
For `a₀, a₁, a₂ ≥ 0` with `a₀² + a₁² + a₂² = 1`, `4x² - y² = 1 + 3(a₀a₁ + a₁a₂ + a₂a₀) ≥ 1 > 0`. -/
theorem threeDft_N3_discriminant (a₀ a₁ a₂ : ℝ)
    (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hnorm : a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 = 1) :
    let x := (a₀ + a₁ + a₂) / Real.sqrt 3
    let ysq := (a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 - a₀ * a₁ - a₁ * a₂ - a₂ * a₀) / 3
    4 * x ^ 2 - ysq = (a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2) + 3 * (a₀ * a₁ + a₁ * a₂ + a₂ * a₀) ∧
      1 ≤ 4 * x ^ 2 - ysq ∧ 0 ≤ ysq ∧ x ^ 2 + 2 * ysq = 1 := by
  intro x ysq
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hxsq : x ^ 2 = (a₀ + a₁ + a₂) ^ 2 / 3 := by dsimp [x]; rw [div_pow, hsq3]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hxsq]; dsimp [ysq]; ring
  · rw [hxsq]; dsimp [ysq]
    have hnonneg : 0 ≤ a₀ * a₁ + a₁ * a₂ + a₂ * a₀ := by positivity
    nlinarith only [hnorm, hnonneg]
  · dsimp [ysq]
    nlinarith only [sq_nonneg (a₀ - a₁), sq_nonneg (a₁ - a₂), sq_nonneg (a₂ - a₀)]
  · rw [hxsq]; dsimp [ysq]; linarith

/-- Helper: exact squared modulus of `x + c y e^{iα}` for `c ∈ {2, -1}` when `cos α = -y / (2x)`. -/
lemma n3_flat_normSq_helper (x y α c : ℝ) (hx : 0 < x)
    (hcos : Real.cos α = -y / (2 * x)) (hsum : x ^ 2 + 2 * y ^ 2 = 1)
    (hc : c = 2 ∨ c = -1) :
    Complex.normSq ((x : ℂ) + ((c * y : ℝ) : ℂ) * Complex.exp (Complex.I * α)) = 1 := by
  have hexp_ns : Complex.normSq (Complex.exp (Complex.I * α)) = 1 := by
    rw [mul_comm Complex.I, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
  have hexp_re : (Complex.exp (Complex.I * α)).re = -y / (2 * x) := by
    rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re, hcos]
  rw [Complex.normSq_add, Complex.normSq_ofReal, map_mul, Complex.normSq_ofReal, hexp_ns, mul_one]
  have hre : ((x : ℂ) * starRingEnd ℂ (((c * y : ℝ) : ℂ) * Complex.exp (Complex.I * α))).re =
      c * x * y * (-y / (2 * x)) := by
    rw [map_mul, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul,
      Complex.conj_re, hexp_re]
    ring
  rw [hre]
  have hcancel : 2 * (c * x * y * (-y / (2 * x))) = -(c * y ^ 2) := by
    field_simp [hx.ne']
  rcases hc with rfl | rfl <;> nlinarith only [hcancel, hsum]

/-- **Theorem 4(b) (Complete End-to-End 3-DFT Pure-State Universality in `ℂ³`):**
Every pure state `ψ : Fin 3 → ℂ` with `∑ k, ‖ψ k‖² = 1` admits phase masks `d₁, d₂, d₃ ∈ 𝕋³`
such that `D₃ F₃ D₂ F₃ D₁ F₃ |0⟩ = ψ`. -/
theorem threeDft_state_universal_N3 (ψ : Fin 3 → ℂ)
    (hψ : ∑ k : Fin 3, ‖ψ k‖ ^ 2 = 1) :
    ∃ d₁ d₂ d₃ : Fin 3 → ℂ,
      (∀ k, ‖d₁ k‖ = 1) ∧ (∀ k, ‖d₂ k‖ = 1) ∧ (∀ k, ‖d₃ k‖ = 1) ∧
      diagMulVec d₃ (dftMat 3 *ᵥ
        diagMulVec d₂ (dftMat 3 *ᵥ
          diagMulVec d₁ (dftMat 3 *ᵥ ketZero 3))) = ψ := by
  let a : Fin 3 → ℝ := fun k ↦ ‖ψ k‖
  let aC : Fin 3 → ℂ := fun k ↦ (a k : ℂ)
  let d₃ : Fin 3 → ℂ := fun k ↦ matchPhase (ψ k) (aC k)
  have hd₃_norm : ∀ k, ‖d₃ k‖ = 1 := fun k ↦ by
    apply norm_matchPhase
    dsimp [aC, a]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hd₃_eq : diagMulVec d₃ aC = ψ := by
    ext k; dsimp [diagMulVec, d₃]
    apply matchPhase_mul_self
    dsimp [aC, a]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  let w : Fin 3 → ℂ := dftAdj 3 *ᵥ aC
  have ha_sq : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1 := by
    simpa [a, Fin.sum_univ_three] using hψ
  let x : ℝ := (a 0 + a 1 + a 2) / Real.sqrt 3
  let ysq : ℝ := (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 - a 0 * a 1 - a 1 * a 2 - a 2 * a 0) / 3
  let y : ℝ := Real.sqrt ysq
  have ⟨_, hdisc_ge, hysq_nn, hxy_sum⟩ := threeDft_N3_discriminant (a 0) (a 1) (a 2)
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) ha_sq
  have hx_nn : 0 ≤ x := by dsimp [x]; positivity
  have hx_pos : 0 < x := by nlinarith only [hdisc_ge, hysq_nn, hx_nn]
  have hy_sq : y ^ 2 = ysq := Real.sq_sqrt hysq_nn
  have hxy_sum' : x ^ 2 + 2 * y ^ 2 = 1 := by rw [hy_sq]; exact hxy_sum
  have hw0_norm : ‖w 0‖ = x := by
    have hw0_eq : w 0 = (x : ℂ) := by
      dsimp [w, x, aC]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, dftAdj3_entry, Fin.val_zero,
        zero_mul, pow_zero, mul_one]
      push_cast; ring
    rw [hw0_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx_nn]
  have hw1_eq : w 1 = ((1 / Real.sqrt 3 : ℝ) : ℂ) * ((a 0 : ℂ) + (a 1 : ℂ) * ω₃ + (a 2 : ℂ) * ω₃ ^ 2) := by
    dsimp [w, aC]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, dftAdj3_entry, Fin.val_zero,
      Fin.val_one, Fin.val_two, one_mul, pow_zero, pow_one, mul_one]
    ring
  have hw1_norm : ‖w 1‖ = y := by
    have hnormsq : Complex.normSq (w 1) = ysq := by
      have hmulC : ((a 0 : ℂ) + (a 1 : ℂ) * ω₃ + (a 2 : ℂ) * ω₃ ^ 2) *
          starRingEnd ℂ ((a 0 : ℂ) + (a 1 : ℂ) * ω₃ + (a 2 : ℂ) * ω₃ ^ 2) =
          (((a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 - a 0 * a 1 - a 1 * a 2 - a 2 * a 0 : ℝ)) : ℂ) := by
        simp only [map_add, map_mul, Complex.conj_ofReal, map_pow, ω₃_conj]
        have h3 := ω₃_pow_three
        have hs := ω₃_sum_zero
        push_cast
        linear_combination ((a 0 : ℂ) * a 1 + a 1 * a 2 + a 2 * a 0) * hs +
          ((a 1 : ℂ) ^ 2 + (a 2 : ℂ) ^ 2 * ω₃ ^ 3 + (a 2 : ℂ) ^ 2 +
            (a 1 : ℂ) * a 2 * ω₃ ^ 2 + (a 1 : ℂ) * a 2 * ω₃ + (a 0 : ℂ) * a 2 * ω₃) * h3
      have hns_inner : Complex.normSq ((a 0 : ℂ) + (a 1 : ℂ) * ω₃ + (a 2 : ℂ) * ω₃ ^ 2) =
          a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 - a 0 * a 1 - a 1 * a 2 - a 2 * a 0 := by
        have h := Complex.mul_conj ((a 0 : ℂ) + (a 1 : ℂ) * ω₃ + (a 2 : ℂ) * ω₃ ^ 2)
        rw [hmulC] at h
        exact_mod_cast h.symm
      rw [hw1_eq, map_mul, Complex.normSq_ofReal, hns_inner]
      have hsq3 : (1 / Real.sqrt 3) * (1 / Real.sqrt 3) = 1 / 3 := by
        rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
      rw [hsq3]; dsimp [ysq]; ring
    have hsq : ‖w 1‖ ^ 2 = y ^ 2 := by rw [← Complex.normSq_eq_norm_sq, hnormsq, hy_sq]
    nlinarith only [hsq, norm_nonneg (w 1), Real.sqrt_nonneg ysq]
  have hw2_norm : ‖w 2‖ = y := by
    have hconj_eq : w 2 = starRingEnd ℂ (w 1) := by
      have hw2_eq : w 2 = ((1 / Real.sqrt 3 : ℝ) : ℂ) * ((a 0 : ℂ) + (a 1 : ℂ) * ω₃ ^ 2 + (a 2 : ℂ) * ω₃) := by
        dsimp [w, aC]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, dftAdj3_entry, Fin.val_zero,
          Fin.val_one, Fin.val_two, mul_zero, mul_one, pow_zero]
        have h4 : ω₃ ^ (2 * 2) = ω₃ := by
          calc ω₃ ^ (2 * 2) = ω₃ ^ 3 * ω₃ := by ring
            _ = ω₃ := by rw [ω₃_pow_three, one_mul]
        rw [h4]; ring
      rw [hw2_eq, hw1_eq]
      simp only [map_mul, map_add, Complex.conj_ofReal, map_pow, ω₃_conj]
      have h4 : (ω₃ ^ 2) ^ 2 = ω₃ := by
        calc (ω₃ ^ 2) ^ 2 = ω₃ ^ 3 * ω₃ := by ring
          _ = ω₃ := by rw [ω₃_pow_three, one_mul]
      rw [h4]
    rw [hconj_eq, Complex.norm_conj, hw1_norm]
  have hdisc_ge' : 1 ≤ 4 * x ^ 2 - ysq := hdisc_ge
  have hratio_le : |(-y) / (2 * x)| ≤ 1 := by
    rw [abs_div, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (by linarith only [hx_pos])]
    rw [div_le_one (by linarith only [hx_pos])]
    have hy2 : y ^ 2 ≤ (2 * x) ^ 2 := by nlinarith only [hy_sq, hdisc_ge']
    nlinarith only [hy2, Real.sqrt_nonneg ysq, hx_pos]
  let α : ℝ := Real.arccos (-y / (2 * x))
  have hcosα : Real.cos α = -y / (2 * x) := by
    dsimp [α]
    exact Real.cos_arccos (neg_le_of_abs_le hratio_le) (le_of_abs_le hratio_le)
  let v : Fin 3 → ℂ := ![(x : ℂ), (y : ℂ) * Complex.exp (Complex.I * α),
    (y : ℂ) * Complex.exp (Complex.I * α)]
  have hv_norm : ∀ k, ‖w k‖ = ‖v k‖ := by
    intro k; fin_cases k
    · change ‖w 0‖ = ‖(x : ℂ)‖
      rw [hw0_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx_nn]
    · change ‖w 1‖ = ‖(y : ℂ) * Complex.exp (Complex.I * α)‖
      rw [hw1_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
    · change ‖w 2‖ = ‖(y : ℂ) * Complex.exp (Complex.I * α)‖
      rw [hw2_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  let d₂ : Fin 3 → ℂ := fun k ↦ matchPhase (w k) (v k)
  have hd₂_norm : ∀ k, ‖d₂ k‖ = 1 := fun k ↦ norm_matchPhase (hv_norm k)
  have hd₂_eq : diagMulVec d₂ v = w := by
    ext k; exact matchPhase_mul_self (hv_norm k)
  let u : Fin 3 → ℂ := dftAdj 3 *ᵥ v
  have hu_flat : ∀ k : Fin 3, ‖u k‖ = 1 / Real.sqrt 3 := by
    intro k
    have hns : Complex.normSq (u k) = 1 / 3 := by
      have huk : u k = ((1 / Real.sqrt 3 : ℝ) : ℂ) *
          ((x : ℂ) + (y : ℂ) * Complex.exp (Complex.I * α) * (ω₃ ^ k.val + ω₃ ^ (2 * k.val))) := by
        dsimp [u]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, dftAdj3_entry, Fin.val_zero,
          Fin.val_one, Fin.val_two, mul_zero, pow_zero, mul_one]
        have hv0 : v 0 = (x : ℂ) := rfl
        have hv1 : v 1 = (y : ℂ) * Complex.exp (Complex.I * α) := rfl
        have hv2 : v 2 = (y : ℂ) * Complex.exp (Complex.I * α) := rfl
        rw [hv0, hv1, hv2, mul_comm k.val 2]
        ring
      have hsq3 : (1 / Real.sqrt 3) * (1 / Real.sqrt 3) = 1 / 3 := by
        rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
      have hterm_inner : Complex.normSq ((x : ℂ) + (y : ℂ) * Complex.exp (Complex.I * α) *
          (ω₃ ^ k.val + ω₃ ^ (2 * k.val))) = 1 := by
        fin_cases k
        · have hrew : (x : ℂ) + (y : ℂ) * Complex.exp (Complex.I * α) * (ω₃ ^ 0 + ω₃ ^ (2 * 0)) =
              (x : ℂ) + (((2 : ℝ) * y : ℝ) : ℂ) * Complex.exp (Complex.I * α) := by
            simp only [mul_zero, pow_zero]; push_cast; ring
          rw [hrew]
          exact n3_flat_normSq_helper x y α 2 hx_pos hcosα hxy_sum' (Or.inl rfl)
        · have hsum1 : ω₃ ^ 1 + ω₃ ^ (2 * 1) = -1 := by
            simp only [pow_one, mul_one]; linear_combination ω₃_sum_zero
          have hrew : (x : ℂ) + (y : ℂ) * Complex.exp (Complex.I * α) * (ω₃ ^ 1 + ω₃ ^ (2 * 1)) =
              (x : ℂ) + (((-1 : ℝ) * y : ℝ) : ℂ) * Complex.exp (Complex.I * α) := by
            rw [hsum1]; push_cast; ring
          rw [hrew]
          exact n3_flat_normSq_helper x y α (-1) hx_pos hcosα hxy_sum' (Or.inr rfl)
        · have hsum2 : ω₃ ^ 2 + ω₃ ^ (2 * 2) = -1 := by
            have h4 : ω₃ ^ (2 * 2) = ω₃ := by
              calc ω₃ ^ (2 * 2) = ω₃ ^ 3 * ω₃ := by ring
                _ = ω₃ := by rw [ω₃_pow_three, one_mul]
            rw [h4]; linear_combination ω₃_sum_zero
          have hrew : (x : ℂ) + (y : ℂ) * Complex.exp (Complex.I * α) * (ω₃ ^ 2 + ω₃ ^ (2 * 2)) =
              (x : ℂ) + (((-1 : ℝ) * y : ℝ) : ℂ) * Complex.exp (Complex.I * α) := by
            rw [hsum2]; push_cast; ring
          rw [hrew]
          exact n3_flat_normSq_helper x y α (-1) hx_pos hcosα hxy_sum' (Or.inr rfl)
      rw [huk, map_mul, Complex.normSq_ofReal, hsq3, hterm_inner, mul_one]
    have hsq : ‖u k‖ ^ 2 = (1 / Real.sqrt 3) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, hns, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    have hpos : (0 : ℝ) ≤ 1 / Real.sqrt 3 := by positivity
    nlinarith only [hsq, norm_nonneg (u k), hpos]
  let d₁ : Fin 3 → ℂ := fun k ↦ ((Real.sqrt 3 : ℝ) : ℂ) * u k
  have hd₁_norm : ∀ k, ‖d₁ k‖ = 1 := by
    intro k; dsimp [d₁]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), hu_flat k]
    field_simp [show Real.sqrt 3 ≠ 0 by positivity]
  refine ⟨d₁, d₂, d₃, hd₁_norm, hd₂_norm, hd₃_norm, ?_⟩
  have hstep1 : diagMulVec d₁ (dftMat 3 *ᵥ ketZero 3) = u := by
    ext k; dsimp [diagMulVec, d₁]
    rw [dftMat_mulVec_ketZero]
    have h1 : ((Real.sqrt 3 : ℝ) : ℂ) * ((1 / Real.sqrt 3 : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul]
      have : Real.sqrt 3 * (1 / Real.sqrt 3) = 1 := by field_simp [show Real.sqrt 3 ≠ 0 by positivity]
      rw [this, Complex.ofReal_one]
    calc ((Real.sqrt 3 : ℝ) : ℂ) * u k * ((1 / Real.sqrt 3 : ℝ) : ℂ)
        = (((Real.sqrt 3 : ℝ) : ℂ) * ((1 / Real.sqrt 3 : ℝ) : ℂ)) * u k := by ring
      _ = u k := by rw [h1, one_mul]
  rw [hstep1]
  have hstep2 : dftMat 3 *ᵥ u = v := by
    dsimp [u]; rw [Matrix.mulVec_mulVec, dftMat3_mul_dftAdj3, Matrix.one_mulVec]
  rw [hstep2, hd₂_eq]
  have hstep3 : dftMat 3 *ᵥ w = aC := by
    dsimp [w]; rw [Matrix.mulVec_mulVec, dftMat3_mul_dftAdj3, Matrix.one_mulVec]
  rw [hstep3, hd₃_eq]

end Theorem4bStateN3

section Theorem5StateN4

lemma exp_two_pi_I_div_four : Complex.exp (2 * Real.pi * Complex.I / 4) = Complex.I := by
  have h : (2 * Real.pi * Complex.I / 4 : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_mul_I]
  simp

lemma dftMat4_mul_dftAdj4 : dftMat 4 * dftAdj 4 = 1 := by
  have hsq4 : ((1 / Real.sqrt 4 : ℝ) : ℂ) * ((1 / Real.sqrt 4 : ℝ) : ℂ) = (1 / 4 : ℂ) := by
    rw [← Complex.ofReal_mul]
    have : (1 / Real.sqrt 4) * (1 / Real.sqrt 4) = 1 / 4 := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
    rw [this]; push_cast; rfl
  have hexp_pos : ∀ n : ℕ, Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / 4) = Complex.I ^ n := by
    intro n
    have h : 2 * Real.pi * Complex.I * (n : ℂ) / 4 = (n : ℂ) * (2 * Real.pi * Complex.I / 4) := by ring
    rw [h, Complex.exp_nat_mul, exp_two_pi_I_div_four]
  have hexp_neg : ∀ n : ℕ, Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) / 4) = (-Complex.I) ^ n := by
    intro n
    have h1 : Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) / 4) =
        starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / 4)) := by
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
      ring
    rw [h1, hexp_pos, map_pow, Complex.conj_I]
  ext i j
  simp only [Matrix.mul_apply, dftMat, dftAdj, Matrix.of_apply, Fin.sum_univ_four, Matrix.one_apply]
  have hpair : ∀ k : Fin 4,
      ((1 / Real.sqrt 4 : ℝ) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (i.val : ℂ) * (k.val : ℂ) / 4) *
        (((1 / Real.sqrt 4 : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (j.val : ℂ) / 4)) =
      (1 / 4 : ℂ) * ((-Complex.I) ^ (i.val * k.val) * Complex.I ^ (k.val * j.val)) := by
    intro k
    have h1 : -2 * Real.pi * Complex.I * (i.val : ℂ) * (k.val : ℂ) / 4 =
        -2 * Real.pi * Complex.I * ((i.val * k.val : ℕ) : ℂ) / 4 := by push_cast; ring
    have h2 : 2 * Real.pi * Complex.I * (k.val : ℂ) * (j.val : ℂ) / 4 =
        2 * Real.pi * Complex.I * ((k.val * j.val : ℕ) : ℂ) / 4 := by push_cast; ring
    rw [h1, h2, hexp_neg, hexp_pos]
    calc ((1 / Real.sqrt 4 : ℝ) : ℂ) * (-Complex.I) ^ (i.val * k.val) *
            (((1 / Real.sqrt 4 : ℝ) : ℂ) * Complex.I ^ (k.val * j.val))
        = (((1 / Real.sqrt 4 : ℝ) : ℂ) * ((1 / Real.sqrt 4 : ℝ) : ℂ)) *
            ((-Complex.I) ^ (i.val * k.val) * Complex.I ^ (k.val * j.val)) := by ring
      _ = (1 / 4 : ℂ) * ((-Complex.I) ^ (i.val * k.val) * Complex.I ^ (k.val * j.val)) := by rw [hsq4]
  simp only [Nat.cast_ofNat]
  simp_rw [hpair]
  fin_cases i <;> fin_cases j <;> simp [pow_succ] <;> ring

/-- **Theorem 5 (Key Algebraic Inequality for `N = 4`):**
For `a₀, a₁, a₂, a₃ ≥ 0` with `a₀² + a₁² + a₂² + a₃² = 1`, setting
`p = a₀ + a₂`, `q = a₁ + a₃`, `u = a₀ - a₂`, `v = a₁ - a₃`, we have
`p² + q² ≥ 1` and `|u² - v²| ≤ p² + q²`. -/
theorem threeDft_N4_inequality (a₀ a₁ a₂ a₃ : ℝ)
    (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃)
    (hnorm : a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 = 1) :
    let p := a₀ + a₂
    let q := a₁ + a₃
    let u := a₀ - a₂
    let v := a₁ - a₃
    1 ≤ p ^ 2 + q ^ 2 ∧ |u ^ 2 - v ^ 2| ≤ p ^ 2 + q ^ 2 := by
  intro p q u v
  have hcross : 0 ≤ a₀ * a₂ + a₁ * a₃ := by positivity
  constructor
  · dsimp [p, q]; nlinarith only [hnorm, hcross]
  · rw [abs_le]
    dsimp [p, q, u, v]
    constructor <;> nlinarith only [hcross, sq_nonneg (a₀ - a₂), sq_nonneg (a₁ - a₃)]

/-- Helper: exact squared modulus `|(a ± i b) / 2|^2 = 1 / 4` when `a² + b² = 1`. -/
lemma normSq_half_add_I (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
    Complex.normSq ((1 / 2 : ℂ) * ((a : ℂ) + Complex.I * (b : ℂ))) = 1 / 4 ∧
      Complex.normSq ((1 / 2 : ℂ) * ((a : ℂ) - Complex.I * (b : ℂ))) = 1 / 4 := by
  have h12 : Complex.normSq (1 / 2 : ℂ) = 1 / 4 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.normSq_ofReal]; ring
  constructor
  · rw [map_mul, h12, Complex.normSq_apply]
    simp only [add_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero,
      sub_self, add_zero, add_im, mul_im, one_mul, zero_add]
    nlinarith only [h]
  · rw [map_mul, h12, Complex.normSq_apply]
    simp only [sub_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero,
      sub_self, sub_zero, sub_im, mul_im, one_mul, zero_sub]
    nlinarith only [h]

/-- **Theorem 5 (New Exact Result — Complete End-to-End 3-DFT Pure-State Universality in `ℂ⁴`):**
Every pure state `ψ : Fin 4 → ℂ` with `∑ k, ‖ψ k‖² = 1` admits explicit closed-form phase masks
`d₁, d₂, d₃ ∈ 𝕋⁴` such that `D₃ F₄ D₂ F₄ D₁ F₄ |0⟩ = ψ`. Together with Theorem 4(a), this
establishes `d_state(4, F_4) = 3`. -/
theorem threeDft_state_universal_N4 (ψ : Fin 4 → ℂ)
    (hψ : ∑ k : Fin 4, ‖ψ k‖ ^ 2 = 1) :
    ∃ d₁ d₂ d₃ : Fin 4 → ℂ,
      (∀ k, ‖d₁ k‖ = 1) ∧ (∀ k, ‖d₂ k‖ = 1) ∧ (∀ k, ‖d₃ k‖ = 1) ∧
      diagMulVec d₃ (dftMat 4 *ᵥ
        diagMulVec d₂ (dftMat 4 *ᵥ
          diagMulVec d₁ (dftMat 4 *ᵥ ketZero 4))) = ψ := by
  let a : Fin 4 → ℝ := fun k ↦ ‖ψ k‖
  let a' : Fin 4 → ℂ := ![(a 0 : ℂ), (a 1 : ℂ), (-(a 2) : ℂ), (-(a 3) : ℂ)]
  let d₃ : Fin 4 → ℂ := fun k ↦ matchPhase (ψ k) (a' k)
  have ha'_norm : ∀ k : Fin 4, ‖ψ k‖ = ‖a' k‖ := by
    intro k; fin_cases k <;> simp [a', a, Complex.norm_real]
  have hd₃_norm : ∀ k, ‖d₃ k‖ = 1 := fun k ↦ norm_matchPhase (ha'_norm k)
  have hd₃_eq : diagMulVec d₃ a' = ψ := by
    ext k; exact matchPhase_mul_self (ha'_norm k)
  let w : Fin 4 → ℂ := dftAdj 4 *ᵥ a'
  have hsqrt4 : Real.sqrt 4 = 2 := by
    have : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  have hexp4 : ∀ n : ℕ, Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / 4) = Complex.I ^ n := by
    intro n
    have h : 2 * Real.pi * Complex.I * (n : ℂ) / 4 = (n : ℂ) * (2 * Real.pi * Complex.I / 4) := by ring
    rw [h, Complex.exp_nat_mul, exp_two_pi_I_div_four]
  have hdftAdj4_entry : ∀ j k : Fin 4, dftAdj 4 j k = (1 / 2 : ℂ) * Complex.I ^ (j.val * k.val) := by
    intro j k
    dsimp [dftAdj]
    rw [hsqrt4]
    have harg : 2 * Real.pi * Complex.I * (j.val : ℂ) * (k.val : ℂ) / 4 =
        2 * Real.pi * Complex.I * ((j.val * k.val : ℕ) : ℂ) / 4 := by push_cast; ring
    rw [harg, hexp4]
    push_cast; rfl
  let p : ℝ := a 0 + a 2
  let q : ℝ := a 1 + a 3
  let u : ℝ := a 0 - a 2
  let s : ℝ := a 1 - a 3
  have ha_sq : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2 = 1 := by
    simpa [a, Fin.sum_univ_four] using hψ
  have ⟨hpq_ge, huv_le⟩ := threeDft_N4_inequality (a 0) (a 1) (a 2) (a 3)
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) ha_sq
  have hw0_eq : w 0 = (((u + s) / 2 : ℝ) : ℂ) := by
    dsimp [w]; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hdftAdj4_entry, a']
    simp [u, s]; ring
  have hw1_eq : w 1 = (1 / 2 : ℂ) * ((p : ℂ) + Complex.I * (q : ℂ)) := by
    dsimp [w]; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hdftAdj4_entry, a']
    simp [p, q, pow_succ]; ring
  have hw2_eq : w 2 = (((u - s) / 2 : ℝ) : ℂ) := by
    dsimp [w]; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hdftAdj4_entry, a']
    simp [u, s, pow_succ]; ring
  have hw3_eq : w 3 = (1 / 2 : ℂ) * ((p : ℂ) - Complex.I * (q : ℂ)) := by
    dsimp [w]; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hdftAdj4_entry, a']
    simp [p, q, pow_succ]; ring
  let r₀ : ℝ := |u + s| / 2
  let r₂ : ℝ := |u - s| / 2
  let y : ℝ := Real.sqrt (p ^ 2 + q ^ 2) / 2
  have hy_sq : 4 * y ^ 2 = p ^ 2 + q ^ 2 := by
    dsimp [y]; rw [div_pow, Real.sq_sqrt (by positivity)]; ring
  have hy_pos : 0 < y := by
    dsimp [y]; have : 0 < Real.sqrt (p ^ 2 + q ^ 2) := Real.sqrt_pos.mpr (by linarith only [hpq_ge])
    linarith only [this]
  have hr0_nn : 0 ≤ r₀ := by dsimp [r₀]; positivity
  have hr2_nn : 0 ≤ r₂ := by dsimp [r₂]; positivity
  have hsum_sq : r₀ ^ 2 + r₂ ^ 2 + 2 * y ^ 2 = 1 := by
    have hr0_sq : r₀ ^ 2 = (u + s) ^ 2 / 4 := by dsimp [r₀]; rw [div_pow, sq_abs]; norm_num
    have hr2_sq : r₂ ^ 2 = (u - s) ^ 2 / 4 := by dsimp [r₂]; rw [div_pow, sq_abs]; norm_num
    have hident : (u + s) ^ 2 + (u - s) ^ 2 + 2 * (p ^ 2 + q ^ 2) =
        4 * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2) := by
      dsimp [p, q, u, s]; ring
    linarith only [hr0_sq, hr2_sq, hy_sq, hident, ha_sq]
  have hw0_norm : ‖w 0‖ = r₀ := by
    rw [hw0_eq, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hw2_norm : ‖w 2‖ = r₂ := by
    rw [hw2_eq, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hw1_norm : ‖w 1‖ = y := by
    have hns : Complex.normSq (w 1) = y ^ 2 := by
      rw [hw1_eq, map_mul]
      have h12 : Complex.normSq (1 / 2 : ℂ) = 1 / 4 := by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.normSq_ofReal]; ring
      have hpq : Complex.normSq ((p : ℂ) + Complex.I * (q : ℂ)) = p ^ 2 + q ^ 2 := by
        rw [Complex.normSq_apply]; simp [sq]
      rw [h12, hpq]; linarith only [hy_sq]
    have hsq : ‖w 1‖ ^ 2 = y ^ 2 := by rw [← Complex.normSq_eq_norm_sq, hns]
    nlinarith only [hsq, norm_nonneg (w 1), hy_pos]
  have hw3_norm : ‖w 3‖ = y := by
    have hns : Complex.normSq (w 3) = y ^ 2 := by
      rw [hw3_eq, map_mul]
      have h12 : Complex.normSq (1 / 2 : ℂ) = 1 / 4 := by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.normSq_ofReal]; ring
      have hpq : Complex.normSq ((p : ℂ) - Complex.I * (q : ℂ)) = p ^ 2 + q ^ 2 := by
        rw [Complex.normSq_apply]; simp [sq]
      rw [h12, hpq]; linarith only [hy_sq]
    have hsq : ‖w 3‖ ^ 2 = y ^ 2 := by rw [← Complex.normSq_eq_norm_sq, hns]
    nlinarith only [hsq, norm_nonneg (w 3), hy_pos]
  have hprod_le : r₀ * r₂ ≤ y ^ 2 := by
    have h4 : 4 * (r₀ * r₂) = |u ^ 2 - s ^ 2| := by
      dsimp [r₀, r₂]
      have : 4 * (|u + s| / 2 * (|u - s| / 2)) = |u + s| * |u - s| := by ring
      rw [this, ← abs_mul]
      congr 1; ring
    linarith only [h4, huv_le, hy_sq]
  have hratio_mem : -1 ≤ -(r₀ * r₂) / y ^ 2 ∧ -(r₀ * r₂) / y ^ 2 ≤ 1 := by
    have hy2 : 0 < y ^ 2 := sq_pos_of_pos hy_pos
    constructor
    · rw [le_div_iff₀ hy2]; nlinarith only [hprod_le]
    · rw [div_le_iff₀ hy2]; nlinarith only [mul_nonneg hr0_nn hr2_nn, hy2]
  let η : ℝ := Real.arccos (-(r₀ * r₂) / y ^ 2) / 2
  have hcos2η : Real.cos (2 * η) = -(r₀ * r₂) / y ^ 2 := by
    have h2 : 2 * η = Real.arccos (-(r₀ * r₂) / y ^ 2) := by dsimp [η]; ring
    rw [h2, Real.cos_arccos hratio_mem.1 hratio_mem.2]
  let v : Fin 4 → ℂ :=
    ![(r₀ : ℂ), Complex.I * (y : ℂ) * Complex.exp (Complex.I * η),
      (r₂ : ℂ), Complex.I * (y : ℂ) * Complex.exp (-(Complex.I * η))]
  have hv_norm : ∀ k : Fin 4, ‖w k‖ = ‖v k‖ := by
    intro k; fin_cases k
    · change ‖w 0‖ = ‖(r₀ : ℂ)‖
      rw [hw0_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0_nn]
    · change ‖w 1‖ = ‖Complex.I * (y : ℂ) * Complex.exp (Complex.I * η)‖
      rw [hw1_norm, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hy_pos.le, mul_comm Complex.I,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    · change ‖w 2‖ = ‖(r₂ : ℂ)‖
      rw [hw2_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr2_nn]
    · change ‖w 3‖ = ‖Complex.I * (y : ℂ) * Complex.exp (-(Complex.I * η))‖
      have harg : -(Complex.I * (η : ℂ)) = ((-η : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hw3_norm, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hy_pos.le, harg, Complex.norm_exp_ofReal_mul_I, mul_one]
  let d₂ : Fin 4 → ℂ := fun k ↦ matchPhase (w k) (v k)
  have hd₂_norm : ∀ k, ‖d₂ k‖ = 1 := fun k ↦ norm_matchPhase (hv_norm k)
  have hd₂_eq : diagMulVec d₂ v = w := by
    ext k; exact matchPhase_mul_self (hv_norm k)
  let u_vec : Fin 4 → ℂ := dftAdj 4 *ᵥ v
  have hcos_sq : 4 * y ^ 2 * Real.cos η ^ 2 = 2 * y ^ 2 - 2 * r₀ * r₂ := by
    have h2 : Real.cos (2 * η) = 2 * Real.cos η ^ 2 - 1 := Real.cos_two_mul η
    have hy2 : y ^ 2 ≠ 0 := (sq_pos_of_pos hy_pos).ne'
    have hmul : y ^ 2 * Real.cos (2 * η) = -(r₀ * r₂) := by
      rw [hcos2η]; field_simp [hy2]
    nlinarith only [h2, hmul]
  have hsin_sq : 4 * y ^ 2 * Real.sin η ^ 2 = 2 * y ^ 2 + 2 * r₀ * r₂ := by
    have hcs := Real.sin_sq_add_cos_sq η
    nlinarith only [hcos_sq, hcs]
  have hsum_even : (r₀ + r₂) ^ 2 + (2 * y * Real.cos η) ^ 2 = 1 := by
    nlinarith only [hcos_sq, hsum_sq]
  have hsum_odd : (r₀ - r₂) ^ 2 + (2 * y * Real.sin η) ^ 2 = 1 := by
    nlinarith only [hsin_sq, hsum_sq]
  have hu_flat : ∀ k : Fin 4, ‖u_vec k‖ = 1 / 2 := by
    intro k
    have hv0 : v 0 = (r₀ : ℂ) := rfl
    have hv1 : v 1 = Complex.I * (y : ℂ) * Complex.exp (Complex.I * η) := rfl
    have hv2 : v 2 = (r₂ : ℂ) := rfl
    have hv3 : v 3 = Complex.I * (y : ℂ) * Complex.exp (-(Complex.I * η)) := rfl
    have hns : Complex.normSq (u_vec k) = 1 / 4 := by
      fin_cases k
      · have heq : u_vec 0 = (1 / 2 : ℂ) * (((r₀ + r₂ : ℝ) : ℂ) + Complex.I * ((2 * y * Real.cos η : ℝ) : ℂ)) := by
          dsimp [u_vec]; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hdftAdj4_entry,
            hv0, hv1, hv2, hv3]
          simp only [Fin.val_zero, zero_mul, pow_zero, mul_one]
          calc (1 / 2 : ℂ) * (r₀ : ℂ) + (1 / 2 : ℂ) * (Complex.I * (y : ℂ) * Complex.exp (Complex.I * η)) +
              (1 / 2 : ℂ) * (r₂ : ℂ) + (1 / 2 : ℂ) * (Complex.I * (y : ℂ) * Complex.exp (-(Complex.I * η)))
              = (1 / 2 : ℂ) * (((r₀ : ℂ) + (r₂ : ℂ)) + Complex.I * (y : ℂ) *
                  (Complex.exp (Complex.I * η) + Complex.exp (-(Complex.I * η)))) := by ring
            _ = _ := by rw [exp_I_mul_add_exp_neg η]; push_cast; ring
        change Complex.normSq (u_vec 0) = 1 / 4
        rw [heq]; exact (normSq_half_add_I _ _ hsum_even).1
      · have heq : u_vec 1 = (1 / 2 : ℂ) * (((r₀ - r₂ : ℝ) : ℂ) - Complex.I * ((2 * y * Real.sin η : ℝ) : ℂ)) := by
          dsimp [u_vec]; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hdftAdj4_entry,
            hv0, hv1, hv2, hv3]
          have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by
            calc (Complex.I : ℂ) ^ 3 = Complex.I ^ 2 * Complex.I := by ring
              _ = -Complex.I := by rw [Complex.I_sq]; ring
          have hp0 : (1 : Fin 4).val * (0 : Fin 4).val = 0 := rfl
          have hp1 : (1 : Fin 4).val * (1 : Fin 4).val = 1 := rfl
          have hp2 : (1 : Fin 4).val * (2 : Fin 4).val = 2 := rfl
          have hp3 : (1 : Fin 4).val * (3 : Fin 4).val = 3 := rfl
          rw [hp0, hp1, hp2, hp3, pow_zero, mul_one, pow_one, Complex.I_sq, hI3]
          calc (1 / 2 : ℂ) * (r₀ : ℂ) + (1 / 2 : ℂ) * Complex.I * (Complex.I * (y : ℂ) * Complex.exp (Complex.I * η)) +
              (1 / 2 : ℂ) * (-1) * (r₂ : ℂ) + (1 / 2 : ℂ) * (-Complex.I) * (Complex.I * (y : ℂ) * Complex.exp (-(Complex.I * η)))
              = (1 / 2 : ℂ) * (((r₀ : ℂ) - (r₂ : ℂ)) + Complex.I ^ 2 * (y : ℂ) *
                  (Complex.exp (Complex.I * η) - Complex.exp (-(Complex.I * η)))) := by ring
            _ = _ := by rw [Complex.I_sq, exp_I_mul_sub_exp_neg η]; push_cast; ring
        change Complex.normSq (u_vec 1) = 1 / 4
        rw [heq]; exact (normSq_half_add_I _ _ hsum_odd).2
      · have heq : u_vec 2 = (1 / 2 : ℂ) * (((r₀ + r₂ : ℝ) : ℂ) - Complex.I * ((2 * y * Real.cos η : ℝ) : ℂ)) := by
          dsimp [u_vec]; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hdftAdj4_entry,
            hv0, hv1, hv2, hv3]
          have hI4 : (Complex.I : ℂ) ^ 4 = 1 := by
            calc (Complex.I : ℂ) ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
              _ = 1 := by rw [Complex.I_sq]; norm_num
          have hI6 : (Complex.I : ℂ) ^ 6 = -1 := by
            calc (Complex.I : ℂ) ^ 6 = (Complex.I ^ 2) ^ 3 := by ring
              _ = -1 := by rw [Complex.I_sq]; norm_num
          have hp0 : (2 : Fin 4).val * (0 : Fin 4).val = 0 := rfl
          have hp1 : (2 : Fin 4).val * (1 : Fin 4).val = 2 := rfl
          have hp2 : (2 : Fin 4).val * (2 : Fin 4).val = 4 := rfl
          have hp3 : (2 : Fin 4).val * (3 : Fin 4).val = 6 := rfl
          rw [hp0, hp1, hp2, hp3, pow_zero, mul_one, Complex.I_sq, hI4, hI6]
          calc (1 / 2 : ℂ) * (r₀ : ℂ) + (1 / 2 : ℂ) * (-1) * (Complex.I * (y : ℂ) * Complex.exp (Complex.I * η)) +
              (1 / 2 : ℂ) * 1 * (r₂ : ℂ) + (1 / 2 : ℂ) * (-1) * (Complex.I * (y : ℂ) * Complex.exp (-(Complex.I * η)))
              = (1 / 2 : ℂ) * (((r₀ : ℂ) + (r₂ : ℂ)) - Complex.I * (y : ℂ) *
                  (Complex.exp (Complex.I * η) + Complex.exp (-(Complex.I * η)))) := by ring
            _ = _ := by rw [exp_I_mul_add_exp_neg η]; push_cast; ring
        change Complex.normSq (u_vec 2) = 1 / 4
        rw [heq]; exact (normSq_half_add_I _ _ hsum_even).2
      · have heq : u_vec 3 = (1 / 2 : ℂ) * (((r₀ - r₂ : ℝ) : ℂ) + Complex.I * ((2 * y * Real.sin η : ℝ) : ℂ)) := by
          dsimp [u_vec]; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hdftAdj4_entry,
            hv0, hv1, hv2, hv3]
          have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by
            calc (Complex.I : ℂ) ^ 3 = Complex.I ^ 2 * Complex.I := by ring
              _ = -Complex.I := by rw [Complex.I_sq]; ring
          have hI6 : (Complex.I : ℂ) ^ 6 = -1 := by
            calc (Complex.I : ℂ) ^ 6 = (Complex.I ^ 2) ^ 3 := by ring
              _ = -1 := by rw [Complex.I_sq]; norm_num
          have hI9 : (Complex.I : ℂ) ^ 9 = Complex.I := by
            calc (Complex.I : ℂ) ^ 9 = (Complex.I ^ 2) ^ 4 * Complex.I := by ring
              _ = Complex.I := by rw [Complex.I_sq]; norm_num
          have hp0 : (3 : Fin 4).val * (0 : Fin 4).val = 0 := rfl
          have hp1 : (3 : Fin 4).val * (1 : Fin 4).val = 3 := rfl
          have hp2 : (3 : Fin 4).val * (2 : Fin 4).val = 6 := rfl
          have hp3 : (3 : Fin 4).val * (3 : Fin 4).val = 9 := rfl
          rw [hp0, hp1, hp2, hp3, pow_zero, mul_one, hI3, hI6, hI9]
          calc (1 / 2 : ℂ) * (r₀ : ℂ) + (1 / 2 : ℂ) * (-Complex.I) * (Complex.I * (y : ℂ) * Complex.exp (Complex.I * η)) +
              (1 / 2 : ℂ) * (-1) * (r₂ : ℂ) + (1 / 2 : ℂ) * Complex.I * (Complex.I * (y : ℂ) * Complex.exp (-(Complex.I * η)))
              = (1 / 2 : ℂ) * (((r₀ : ℂ) - (r₂ : ℂ)) - Complex.I ^ 2 * (y : ℂ) *
                  (Complex.exp (Complex.I * η) - Complex.exp (-(Complex.I * η)))) := by ring
            _ = _ := by rw [Complex.I_sq, exp_I_mul_sub_exp_neg η]; push_cast; ring
        change Complex.normSq (u_vec 3) = 1 / 4
        rw [heq]; exact (normSq_half_add_I _ _ hsum_odd).1
    have hsq : ‖u_vec k‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, hns]; norm_num
    nlinarith only [hsq, norm_nonneg (u_vec k)]
  let d₁ : Fin 4 → ℂ := fun k ↦ (2 : ℂ) * u_vec k
  have hd₁_norm : ∀ k, ‖d₁ k‖ = 1 := by
    intro k; dsimp [d₁]
    rw [norm_mul, Complex.norm_ofNat, hu_flat k]; norm_num
  refine ⟨d₁, d₂, d₃, hd₁_norm, hd₂_norm, hd₃_norm, ?_⟩
  have hstep1 : diagMulVec d₁ (dftMat 4 *ᵥ ketZero 4) = u_vec := by
    ext k; dsimp [diagMulVec, d₁]
    rw [dftMat_mulVec_ketZero]
    simp only [Nat.cast_ofNat]
    rw [hsqrt4]
    push_cast; ring
  rw [hstep1]
  have hstep2 : dftMat 4 *ᵥ u_vec = v := by
    dsimp [u_vec]; rw [Matrix.mulVec_mulVec, dftMat4_mul_dftAdj4, Matrix.one_mulVec]
  rw [hstep2, hd₂_eq]
  have hstep3 : dftMat 4 *ᵥ w = a' := by
    dsimp [w]; rw [Matrix.mulVec_mulVec, dftMat4_mul_dftAdj4, Matrix.one_mulVec]
  rw [hstep3, hd₃_eq]

end Theorem5StateN4

end T2DftDepth
