import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Part II: Conic-Rank Invariance, PSD Factorizations, Trace-Squared Rank Floors, and Split-K Bounds

This module formalizes the self-contained algebraic, spectral, and arithmetic core of **Part II**
of *Memory-Traffic, Factorization-Rank and Streaming-Memory Lower Bounds for Softmax Attention* (`paper/manuscript.tex`):

1. **Lemma II.0 (`nonnegRankLE`, `psdRankLE`, `nonnegRankLE_left_diag_mul_iff`,
   `psdRankLE_left_diag_mul_iff`, `nonnegRankLE_two_sided_diag_mul_iff`,
   `psdRankLE_two_sided_diag_mul_iff`):**
   Exact nonnegative rank and real positive semidefinite (PSD) rank definitions using Mathlib's
   `Matrix.PosSemidef`, proving invariance under arbitrary left and two-sided strictly positive
   diagonal scaling (including softmax row normalization and learnable attention sinks).
2. **Theorem II.2B Core (`rankOneMatrix_posSemidef`, `trace_rankOneMatrix_mul`,
   `thm_II2B_squared_feature_map`):**
   For any real feature maps `u : I → Fin r → ℝ` and `v : J → Fin r → ℝ`, the entrywise-squared
   inner-product matrix `M i j = (u_i · v_j)^2` is entrywise nonnegative and satisfies
   `psdRankLE M r` via rank-1 PSD matrices `F_i = u_i u_iᵀ`, `G_j = v_j v_jᵀ`.
3. **Rank-floor lemmas for a withdrawn earlier statement, not used by any proof of the paper
   (`frobInner_sq_le_opNorm_sq_mul_rank_mul_frobNormSq`,
   `trace_sq_le_rank_mul_frobNormSq`, `rank_ge_trace_sq_div_frob`, `thm_II2C2_rank_floor`,
   `thm_II2C2_guard_necessary_sign_flip`):**
   Unconditional spectral proof of the von Neumann / Cauchy-Schwarz rank inequality
   `⟨A, W⟩^2 ≤ ‖Wᵀ‖_op^2 * rank(A) * ‖A‖_F^2` and trace-squared rank floor
   `(tr A)^2 ≤ rank(A) * ‖A‖_F^2` for arbitrary real matrices, a rank
   floor under the positivity guard `ε + τ < 1`,
   and an explicit zero-rank counterexample proving `1 - ε - τ > 0` is strictly necessary to
   prevent sign-flip errors.
4. **Theorem II.4A(2) Core (`splitK`, `splitK_h0`, `splitK_ge_two`, `splitK_div_lt_Rstar`,
   `splitK_holder_balance_exact`, `thm_II4A2_splitK_contradiction_step`):**
   Exact repaired `M`-dependent Split-K contradiction arithmetic showing `K = ⌊2 M h N / R_*⌋ + 1`
   guarantees `K ≥ 2`, `2 M h N / K < R_*`, `T M < R_*`, and the exact `4 / 400 = 1 / 100`
   Hölder-balance contradiction inequality.
-/

namespace AttentionBounds

open scoped Matrix

/-! ## Section 1: Lemma II.0 — Positive-Diagonal Invariance of Nonnegative and PSD Rank -/

/-- Exact nonnegative rank `≤ r`: `A i j = ∑ k : Fin r, U i k * V j k` with `U, V ≥ 0`. -/
def nonnegRankLE {I J : Type*} (A : Matrix I J ℝ) (r : ℕ) : Prop :=
  ∃ (U : I → Fin r → ℝ) (V : J → Fin r → ℝ),
    (∀ i k, 0 ≤ U i k) ∧ (∀ j k, 0 ≤ V j k) ∧
    ∀ i j, A i j = ∑ k : Fin r, U i k * V j k

/-- Exact real positive semidefinite (PSD) rank `≤ r`: `A i j = tr(F i * G j)` with `F i, G j`
real symmetric PSD `r × r` matrices. -/
def psdRankLE {I J : Type*} (A : Matrix I J ℝ) (r : ℕ) : Prop :=
  ∃ (F : I → Matrix (Fin r) (Fin r) ℝ) (G : J → Matrix (Fin r) (Fin r) ℝ),
    (∀ i, (F i).PosSemidef) ∧ (∀ j, (G j).PosSemidef) ∧
    ∀ i j, A i j = (F i * G j).trace

/-- Nonnegative rank `≤ r` implies PSD rank `≤ r` via diagonal PSD matrices. -/
theorem nonnegRankLE_implies_psdRankLE {I J : Type*} {A : Matrix I J ℝ} {r : ℕ}
    (h : nonnegRankLE A r) : psdRankLE A r := by
  rcases h with ⟨U, V, hU, hV, hA⟩
  refine ⟨fun i ↦ Matrix.diagonal (U i), fun j ↦ Matrix.diagonal (V j),
    fun i ↦ Matrix.PosSemidef.diagonal (hU i),
    fun j ↦ Matrix.PosSemidef.diagonal (hV j), fun i j ↦ ?_⟩
  rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, hA i j]

/-- Left scaling by a nonnegative diagonal preserves `nonnegRankLE`. -/
theorem nonnegRankLE_left_diag_mul {I J : Type*} {A : Matrix I J ℝ} {r : ℕ}
    {d : I → ℝ} (hd : ∀ i, 0 ≤ d i) (hA : nonnegRankLE A r) :
    nonnegRankLE (Matrix.of fun i j ↦ d i * A i j) r := by
  rcases hA with ⟨U, V, hU, hV, hEq⟩
  refine ⟨fun i k ↦ d i * U i k, V,
    fun i k ↦ mul_nonneg (hd i) (hU i k), hV, fun i j ↦ ?_⟩
  simp only [Matrix.of_apply, hEq i j, Finset.mul_sum, mul_assoc]

/-- **Lemma II.0 (Left Positive-Diagonal Invariance of Nonnegative Rank):**
Left-multiplying by any strictly positive diagonal matrix preserves `nonnegRankLE` identically. -/
theorem nonnegRankLE_left_diag_mul_iff {I J : Type*} (A : Matrix I J ℝ) (r : ℕ)
    {d : I → ℝ} (hd : ∀ i, 0 < d i) :
    nonnegRankLE (Matrix.of fun i j ↦ d i * A i j) r ↔ nonnegRankLE A r := by
  constructor
  · intro h
    have hinv := nonnegRankLE_left_diag_mul (d := fun i ↦ (d i)⁻¹)
      (fun i ↦ (inv_pos.mpr (hd i)).le) h
    convert hinv using 1
    ext i j
    simp [inv_mul_cancel_left₀ (hd i).ne']
  · exact nonnegRankLE_left_diag_mul (fun i ↦ (hd i).le)

/-- **Lemma II.0 (Two-Sided Positive-Diagonal Invariance of Nonnegative Rank):**
Scaling `A i j ↦ d₁ i * A i j * d₂ j` by strictly positive diagonals preserves `nonnegRankLE`. -/
theorem nonnegRankLE_two_sided_diag_mul_iff {I J : Type*} (A : Matrix I J ℝ) (r : ℕ)
    {d₁ : I → ℝ} {d₂ : J → ℝ} (hd₁ : ∀ i, 0 < d₁ i) (hd₂ : ∀ j, 0 < d₂ j) :
    nonnegRankLE (Matrix.of fun i j ↦ d₁ i * A i j * d₂ j) r ↔ nonnegRankLE A r := by
  constructor
  · rintro ⟨U, V, hU, hV, hEq⟩
    refine ⟨fun i k ↦ (d₁ i)⁻¹ * U i k, fun j k ↦ (d₂ j)⁻¹ * V j k,
      fun i k ↦ mul_nonneg (inv_pos.mpr (hd₁ i)).le (hU i k),
      fun j k ↦ mul_nonneg (inv_pos.mpr (hd₂ j)).le (hV j k), fun i j ↦ ?_⟩
    have h1 : d₁ i * A i j * d₂ j = ∑ k : Fin r, U i k * V j k := hEq i j
    have hsum : (∑ k : Fin r, (d₁ i)⁻¹ * U i k * ((d₂ j)⁻¹ * V j k)) =
        (d₁ i)⁻¹ * (d₂ j)⁻¹ * ∑ k : Fin r, U i k * V j k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hsum, ← h1]
    have h1ne : d₁ i ≠ 0 := (hd₁ i).ne'
    have h2ne : d₂ j ≠ 0 := (hd₂ j).ne'
    field_simp
  · rintro ⟨U, V, hU, hV, hEq⟩
    refine ⟨fun i k ↦ d₁ i * U i k, fun j k ↦ d₂ j * V j k,
      fun i k ↦ mul_nonneg (hd₁ i).le (hU i k),
      fun j k ↦ mul_nonneg (hd₂ j).le (hV j k), fun i j ↦ ?_⟩
    simp only [Matrix.of_apply, hEq i j, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring

/-- Left scaling by a nonnegative diagonal preserves `psdRankLE`. -/
theorem psdRankLE_left_diag_mul {I J : Type*} {A : Matrix I J ℝ} {r : ℕ}
    {d : I → ℝ} (hd : ∀ i, 0 ≤ d i) (hA : psdRankLE A r) :
    psdRankLE (Matrix.of fun i j ↦ d i * A i j) r := by
  rcases hA with ⟨F, G, hF, hG, hEq⟩
  refine ⟨fun i ↦ d i • F i, G, fun i ↦ (hF i).smul (hd i), hG, fun i j ↦ ?_⟩
  simp only [Matrix.of_apply, hEq i j, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

/-- **Lemma II.0 (Left Positive-Diagonal Invariance of PSD Rank):**
Left-multiplying by any strictly positive diagonal matrix preserves `psdRankLE` identically. -/
theorem psdRankLE_left_diag_mul_iff {I J : Type*} (A : Matrix I J ℝ) (r : ℕ)
    {d : I → ℝ} (hd : ∀ i, 0 < d i) :
    psdRankLE (Matrix.of fun i j ↦ d i * A i j) r ↔ psdRankLE A r := by
  constructor
  · intro h
    have hinv := psdRankLE_left_diag_mul (d := fun i ↦ (d i)⁻¹)
      (fun i ↦ (inv_pos.mpr (hd i)).le) h
    convert hinv using 1
    ext i j
    simp [inv_mul_cancel_left₀ (hd i).ne']
  · exact psdRankLE_left_diag_mul (fun i ↦ (hd i).le)

/-- **Lemma II.0 (Two-Sided Positive-Diagonal Invariance of PSD Rank):**
Scaling `A i j ↦ d₁ i * A i j * d₂ j` by strictly positive diagonals preserves `psdRankLE`. -/
theorem psdRankLE_two_sided_diag_mul_iff {I J : Type*} (A : Matrix I J ℝ) (r : ℕ)
    {d₁ : I → ℝ} {d₂ : J → ℝ} (hd₁ : ∀ i, 0 < d₁ i) (hd₂ : ∀ j, 0 < d₂ j) :
    psdRankLE (Matrix.of fun i j ↦ d₁ i * A i j * d₂ j) r ↔ psdRankLE A r := by
  constructor
  · rintro ⟨F, G, hF, hG, hEq⟩
    refine ⟨fun i ↦ (d₁ i)⁻¹ • F i, fun j ↦ (d₂ j)⁻¹ • G j,
      fun i ↦ (hF i).smul (inv_pos.mpr (hd₁ i)).le,
      fun j ↦ (hG j).smul (inv_pos.mpr (hd₂ j)).le, fun i j ↦ ?_⟩
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    have h1 : d₁ i * A i j * d₂ j = (F i * G j).trace := hEq i j
    rw [← h1]
    have h1ne : d₁ i ≠ 0 := (hd₁ i).ne'
    have h2ne : d₂ j ≠ 0 := (hd₂ j).ne'
    field_simp
  · rintro ⟨F, G, hF, hG, hEq⟩
    refine ⟨fun i ↦ d₁ i • F i, fun j ↦ d₂ j • G j,
      fun i ↦ (hF i).smul (hd₁ i).le,
      fun j ↦ (hG j).smul (hd₂ j).le, fun i j ↦ ?_⟩
    simp only [Matrix.of_apply, hEq i j, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul]
    ring

/-- **Lemma II.0 Corollary (Row-Normalization and Attention-Sink Invariance):**
Dividing every row `i` by any strictly positive normalizer `Z i > 0` (covering both softmax
partition functions `Z i = ∑_j A i j` and learnable attention sinks `Z i = ∑_j A i j + e^s`)
preserves both `nonnegRankLE` and `psdRankLE` identically. -/
theorem conicRanks_rowNorm_iff {I J : Type*} (A : Matrix I J ℝ) (r : ℕ)
    {Z : I → ℝ} (hZ : ∀ i, 0 < Z i) :
    (nonnegRankLE (Matrix.of fun i j ↦ A i j / Z i) r ↔ nonnegRankLE A r) ∧
    (psdRankLE (Matrix.of fun i j ↦ A i j / Z i) r ↔ psdRankLE A r) := by
  have heq : (Matrix.of fun i j ↦ A i j / Z i) = Matrix.of fun i j ↦ (Z i)⁻¹ * A i j := by
    ext i j
    simp [div_eq_inv_mul]
  rw [heq]
  exact ⟨nonnegRankLE_left_diag_mul_iff A r fun i ↦ inv_pos.mpr (hZ i),
    psdRankLE_left_diag_mul_iff A r fun i ↦ inv_pos.mpr (hZ i)⟩

/-! ## Section 2: Theorem II.2B Core — Rank-1 Squared Feature Map PSD Factorization -/

/-- The rank-1 symmetric outer product `u uᵀ` of a real vector `u : Fin r → ℝ`. -/
def rankOneMatrix {r : ℕ} (u : Fin r → ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.vecMulVec u u

/-- Every real outer product `u uᵀ` is positive semidefinite. -/
theorem rankOneMatrix_posSemidef {r : ℕ} (u : Fin r → ℝ) : (rankOneMatrix u).PosSemidef := by
  simpa [rankOneMatrix] using Matrix.posSemidef_vecMulVec_self_star u

/-- Exact Frobenius inner product of rank-1 matrices: `tr((u uᵀ)(v vᵀ)) = ⟨u, v⟩^2`. -/
theorem trace_rankOneMatrix_mul {r : ℕ} (u v : Fin r → ℝ) :
    (rankOneMatrix u * rankOneMatrix v).trace = (dotProduct u v) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, rankOneMatrix,
    Matrix.vecMulVec_apply, dotProduct]
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- **Theorem II.2B Core (Rank-1 Squared Feature Map PSD Factorization):**
For any real feature maps `u : I → Fin r → ℝ` and `v : J → Fin r → ℝ`, the entrywise-squared
inner-product matrix `M i j = ⟨u i, v j⟩^2` is entrywise nonnegative and satisfies `psdRankLE M r`
via the rank-1 PSD matrices `F i = u_i u_iᵀ` and `G j = v_j v_jᵀ`. -/
theorem thm_II2B_squared_feature_map {I J : Type*} {r : ℕ}
    (u : I → Fin r → ℝ) (v : J → Fin r → ℝ) :
    let M : Matrix I J ℝ := Matrix.of fun i j ↦ (dotProduct (u i) (v j)) ^ 2
    (∀ i j, 0 ≤ M i j) ∧ psdRankLE M r := by
  intro M
  refine ⟨fun i j ↦ sq_nonneg _, ?_⟩
  refine ⟨fun i ↦ rankOneMatrix (u i), fun j ↦ rankOneMatrix (v j),
    fun i ↦ rankOneMatrix_posSemidef (u i),
    fun j ↦ rankOneMatrix_posSemidef (v j), fun i j ↦ ?_⟩
  exact (trace_rankOneMatrix_mul (u i) (v j)).symm

/-! ## Section 3: Spectral Trace-Squared & Von Neumann Rank Floors (lemmas for a withdrawn earlier statement; unused) -/

/-- Squared Frobenius norm `‖A‖_F^2 = ∑_{i, j} A_{i, j}^2` of a real matrix `A`. -/
def frobNormSq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  ∑ i : m, ∑ j : n, (A i j) ^ 2

/-- Frobenius inner product `⟨A, W⟩ = tr(Aᵀ W) = ∑_{i, j} A_{i, j} W_{i, j}`. -/
def frobInner {m n : Type*} [Fintype m] [Fintype n] (A W : Matrix m n ℝ) : ℝ :=
  (Aᵀ * W).trace

/-- Operator `ℓ₂ → ℓ₂` norm bound `‖W‖_op ≤ L` in elementary sum-of-squares form. -/
def opNormBound {m n : Type*} [Fintype m] [Fintype n] (W : Matrix m n ℝ) (L : ℝ) : Prop :=
  ∀ v : n → ℝ, (∑ i : m, (W *ᵥ v) i ^ 2) ≤ L ^ 2 * ∑ j : n, (v j) ^ 2

theorem frobNormSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ frobNormSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem frobNormSq_eq_trace_mul_transpose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : frobNormSq A = (A * Aᵀ).trace := by
  simp only [frobNormSq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    sq]

theorem frobInner_eq_sum {m n : Type*} [Fintype m] [Fintype n] (A W : Matrix m n ℝ) :
    frobInner A W = ∑ i : m, ∑ j : n, A i j * W i j := by
  simp only [frobInner, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

theorem frobInner_one_eq_trace {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    frobInner A 1 = A.trace := by
  simp only [frobInner, Matrix.mul_one, Matrix.trace_transpose]

theorem opNormBound_one {n : Type*} [Fintype n] [DecidableEq n] :
    opNormBound (1 : Matrix n n ℝ) 1 := by
  intro v
  simp [Matrix.one_mulVec]

/-- **Spectral Von Neumann / Cauchy-Schwarz Rank Inequality (unused by the paper):**
For arbitrary real matrices `A, W : Matrix m n ℝ`, if `Wᵀ` has operator norm at most `L`, then
`⟨A, W⟩^2 ≤ L^2 * rank(A) * ‖A‖_F^2`. Proved completely from Mathlib's real spectral theorem on
`A * Aᵀ` without any unproved singular-value assumptions. -/
theorem frobInner_sq_le_opNorm_sq_mul_rank_mul_frobNormSq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] (A W : Matrix m n ℝ) {L : ℝ} (hW : opNormBound Wᵀ L) :
    (frobInner A W) ^ 2 ≤ L ^ 2 * (A.rank : ℝ) * frobNormSq A := by
  classical
  have hB : (A * Aᵀ).IsHermitian := by
    change (A * Aᵀ)ᴴ = A * Aᵀ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  let U : Matrix m m ℝ := hB.eigenvectorUnitary
  have hU_mul : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hB.eigenvectorUnitary
  have hU_mul' : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hB.eigenvectorUnitary
  have hdiag : Uᵀ * (A * Aᵀ) * U = Matrix.diagonal hB.eigenvalues := by
    have h := hB.conjStarAlgAut_star_eigenvectorUnitary
    simpa [U, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using h
  let M : Matrix m n ℝ := Uᵀ * A
  let Z : Matrix m n ℝ := Uᵀ * W
  have hMMt : M * Mᵀ = Matrix.diagonal hB.eigenvalues := by
    calc
      M * Mᵀ = Uᵀ * A * (Aᵀ * U) := by simp [M, Matrix.transpose_mul]
      _ = Uᵀ * (A * Aᵀ) * U := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal hB.eigenvalues := hdiag
  have hrow_norm : ∀ i : m, (∑ j : n, (M i j) ^ 2) = hB.eigenvalues i := by
    intro i
    have hi := congrFun (congrFun hMMt i) i
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply_eq, sq] using hi
  let S : Finset m := Finset.univ.filter fun i : m ↦ hB.eigenvalues i ≠ 0
  have hM_zero : ∀ i : m, i ∉ S → ∀ j : n, M i j = 0 := by
    intro i hi j
    have heig : hB.eigenvalues i = 0 := by
      simpa [S] using hi
    have hsum0 : (∑ j' : n, (M i j') ^ 2) = 0 := by rw [hrow_norm i, heig]
    have hsq0 : (M i j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ ↦ sq_nonneg (M i j'))).mp hsum0 j
        (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hsq0
  have hinner : frobInner A W = ∑ p ∈ S ×ˢ (Finset.univ : Finset n), M p.1 p.2 * Z p.1 p.2 := by
    have htr : frobInner A W = frobInner M Z := by
      simp only [frobInner, M, Z, Matrix.transpose_mul, Matrix.transpose_transpose]
      calc
        (Aᵀ * W).trace = (Aᵀ * ((1 : Matrix m m ℝ) * W)).trace := by rw [Matrix.one_mul]
        _ = (Aᵀ * (U * Uᵀ * W)).trace := by rw [hU_mul']
        _ = (Aᵀ * U * (Uᵀ * W)).trace := by simp only [Matrix.mul_assoc]
    rw [htr, frobInner_eq_sum, Finset.sum_product]
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ?_
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hM_zero i hi j, zero_mul]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (S ×ˢ (Finset.univ : Finset n))
    (fun p : m × n ↦ M p.1 p.2) (fun p : m × n ↦ Z p.1 p.2)
  rw [← hinner] at hcs
  have hM_frob : (∑ p ∈ S ×ˢ (Finset.univ : Finset n), (M p.1 p.2) ^ 2) ≤ frobNormSq A := by
    rw [Finset.sum_product]
    calc
      (∑ i ∈ S, ∑ j : n, (M i j) ^ 2) ≤ ∑ i : m, ∑ j : n, (M i j) ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun i ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
      _ = frobNormSq M := rfl
      _ = (M * Mᵀ).trace := frobNormSq_eq_trace_mul_transpose M
      _ = (Uᵀ * (A * Aᵀ) * U).trace := by rw [hMMt, hdiag]
      _ = (U * Uᵀ * (A * Aᵀ)).trace := by
        rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
      _ = (A * Aᵀ).trace := by rw [hU_mul', Matrix.one_mul]
      _ = frobNormSq A := (frobNormSq_eq_trace_mul_transpose A).symm
  have hZ_bound :
      (∑ p ∈ S ×ˢ (Finset.univ : Finset n), (Z p.1 p.2) ^ 2) ≤ (S.card : ℝ) * L ^ 2 := by
    rw [Finset.sum_product]
    have hrow : ∀ i : m, (∑ j : n, (Z i j) ^ 2) ≤ L ^ 2 := by
      intro i
      let u : m → ℝ := fun k ↦ U k i
      have hcol : ∀ j : n, Z i j = (Wᵀ *ᵥ u) j := by
        intro j
        simp [Z, u, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
      have hunit : (∑ k : m, (u k) ^ 2) = 1 := by
        have hi := congrFun (congrFun hU_mul i) i
        simpa [u, Matrix.mul_apply, Matrix.transpose_apply, sq] using hi
      calc
        (∑ j : n, (Z i j) ^ 2) = ∑ j : n, (Wᵀ *ᵥ u) j ^ 2 := by simp_rw [hcol]
        _ ≤ L ^ 2 * ∑ k : m, (u k) ^ 2 := hW u
        _ = L ^ 2 := by rw [hunit, mul_one]
    calc
      (∑ i ∈ S, ∑ j : n, (Z i j) ^ 2) ≤ ∑ _i ∈ S, L ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hrow i
      _ = (S.card : ℝ) * L ^ 2 := by simp
  have hcard : S.card = A.rank := by
    have hrank1 : (A * Aᵀ).rank = A.rank := Matrix.rank_self_mul_transpose A
    have hrank2 : (A * Aᵀ).rank = Fintype.card {i : m // hB.eigenvalues i ≠ 0} :=
      hB.rank_eq_card_non_zero_eigs
    rw [← hrank1, hrank2, Fintype.card_subtype]
  have h1 : 0 ≤ ∑ p ∈ S ×ˢ (Finset.univ : Finset n), (M p.1 p.2) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2 : 0 ≤ (S.card : ℝ) * L ^ 2 := by positivity
  calc
    (frobInner A W) ^ 2
        ≤ (∑ p ∈ S ×ˢ (Finset.univ : Finset n), (M p.1 p.2) ^ 2) *
            (∑ p ∈ S ×ˢ (Finset.univ : Finset n), (Z p.1 p.2) ^ 2) := hcs
    _ ≤ frobNormSq A * ((S.card : ℝ) * L ^ 2) :=
        mul_le_mul hM_frob hZ_bound (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (frobNormSq_nonneg A)
    _ = L ^ 2 * (A.rank : ℝ) * frobNormSq A := by rw [hcard]; ring

/-- **Universal Trace-Squared Rank Floor:**
For every real square matrix `A : Matrix n n ℝ` (no symmetry hypothesis needed),
`(tr A)^2 ≤ rank(A) * ‖A‖_F^2`. -/
theorem trace_sq_le_rank_mul_frobNormSq {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) :
    (A.trace) ^ 2 ≤ (A.rank : ℝ) * frobNormSq A := by
  have h := frobInner_sq_le_opNorm_sq_mul_rank_mul_frobNormSq A (1 : Matrix n n ℝ)
    (by simpa [Matrix.transpose_one] using opNormBound_one (n := n))
  simpa [frobInner_one_eq_trace] using h

/-- Direct spectral-theorem specialization of `(tr A)^2 ≤ rank(A) * ‖A‖_F^2` for symmetric
(`IsHermitian`) real matrices. -/
theorem trace_sq_le_rank_mul_frobNormSq_hermitian {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (_hA : A.IsHermitian) :
    (A.trace) ^ 2 ≤ (A.rank : ℝ) * frobNormSq A :=
  trace_sq_le_rank_mul_frobNormSq A

/-- **Trace-Squared Rank Floor in Division Form:**
If `A.trace ≥ s > 0` and `‖A‖_F^2 ≤ F` (`0 < F`), then `rank(A) ≥ s^2 / F`. -/
theorem rank_ge_trace_sq_div_frob {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {s F : ℝ} (hs : 0 < s) (htr : s ≤ A.trace)
    (hfrob : frobNormSq A ≤ F) (hF : 0 < F) :
    s ^ 2 / F ≤ (A.rank : ℝ) := by
  have h1 : s ^ 2 ≤ (A.trace) ^ 2 := pow_le_pow_left₀ hs.le htr 2
  have h2 : (A.trace) ^ 2 ≤ (A.rank : ℝ) * frobNormSq A := trace_sq_le_rank_mul_frobNormSq A
  have h3 : (A.rank : ℝ) * frobNormSq A ≤ (A.rank : ℝ) * F :=
    mul_le_mul_of_nonneg_left hfrob (Nat.cast_nonneg _)
  rw [div_le_iff₀ hF]
  linarith

/-- **Rank Floor with Explicit Positivity Guard `ε + τ < 1` (unused by the paper):**
Let `Ptilde, W : Matrix m n ℝ` with `‖Wᵀ‖_op ≤ L` (`L > 0`), `‖Ptilde‖_F^2 ≤ (1 + ε)^2 N`,
`1 + ε > 0`, `N > 0`, and `⟨Ptilde, W⟩ ≥ (1 - ε - τ) N`. Under the audited positivity guard
`ε + τ < 1`, we have
`rank(Ptilde) ≥ ((1 - ε - τ) / (1 + ε))^2 * (N / L^2)`. -/
theorem thm_II2C2_rank_floor {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (Ptilde W : Matrix m n ℝ) {ε τ N L : ℝ}
    (hguard : ε + τ < 1)
    (h1eps : 0 < 1 + ε)
    (hN : 0 < N)
    (hL : 0 < L)
    (hW : opNormBound Wᵀ L)
    (hinner : (1 - ε - τ) * N ≤ frobInner Ptilde W)
    (hfrob : frobNormSq Ptilde ≤ (1 + ε) ^ 2 * N) :
    ((1 - ε - τ) / (1 + ε)) ^ 2 * (N / L ^ 2) ≤ (Ptilde.rank : ℝ) := by
  have hpos : 0 < 1 - ε - τ := by linarith
  have hsq : ((1 - ε - τ) * N) ^ 2 ≤ (frobInner Ptilde W) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hinner 2
  have hvn := frobInner_sq_le_opNorm_sq_mul_rank_mul_frobNormSq Ptilde W hW
  have hmul : L ^ 2 * (Ptilde.rank : ℝ) * frobNormSq Ptilde ≤
      L ^ 2 * (Ptilde.rank : ℝ) * ((1 + ε) ^ 2 * N) :=
    mul_le_mul_of_nonneg_left hfrob (by positivity)
  have hcomb : ((1 - ε - τ) * N) ^ 2 ≤ L ^ 2 * (Ptilde.rank : ℝ) * ((1 + ε) ^ 2 * N) :=
    hsq.trans (hvn.trans hmul)
  have hdenom : 0 < L ^ 2 * (1 + ε) ^ 2 := by positivity
  have hrew : ((1 - ε - τ) / (1 + ε)) ^ 2 * (N / L ^ 2) =
      ((1 - ε - τ) ^ 2 * N) / (L ^ 2 * (1 + ε) ^ 2) := by
    field_simp
  rw [hrew, div_le_iff₀ hdenom]
  have hcancel : (1 - ε - τ) ^ 2 * N * N ≤ (Ptilde.rank : ℝ) * (L ^ 2 * (1 + ε) ^ 2) * N := by
    linarith [show ((1 - ε - τ) * N) ^ 2 = (1 - ε - τ) ^ 2 * N * N by ring,
      show L ^ 2 * (Ptilde.rank : ℝ) * ((1 + ε) ^ 2 * N) =
        (Ptilde.rank : ℝ) * (L ^ 2 * (1 + ε) ^ 2) * N by ring]
  exact le_of_mul_le_mul_right hcancel hN

/-- **Necessity of the Audited `ε + τ < 1` Guard (Sign-Flip Counterexample):**
If the guard fails strictly (`1 < ε + τ`, i.e., `1 - ε - τ < 0`), then the zero matrix
`Ptilde = 0` satisfies both `⟨Ptilde, W⟩ ≥ (1 - ε - τ) N` and `‖Ptilde‖_F^2 ≤ (1 + ε)^2 N`, yet
`rank(0) = 0 < ((1 - ε - τ) / (1 + ε))^2 * (N / L^2)`. Thus `ε + exp(-δ^2 d / 2) < 1` is
strictly required to prevent sign-flip squaring errors. -/
theorem thm_II2C2_guard_necessary_sign_flip {m n : Type*} [Fintype m] [Fintype n]
    (W : Matrix m n ℝ) {ε τ N L : ℝ}
    (hfail : 1 < ε + τ) (h1eps : 0 < 1 + ε) (hN : 0 < N) (hL : 0 < L) :
    let P0 : Matrix m n ℝ := 0
    (1 - ε - τ) * N ≤ frobInner P0 W ∧
    frobNormSq P0 ≤ (1 + ε) ^ 2 * N ∧
    (P0.rank : ℝ) < ((1 - ε - τ) / (1 + ε)) ^ 2 * (N / L ^ 2) := by
  intro P0
  have hneg : 1 - ε - τ < 0 := by linarith
  have hinner0 : frobInner P0 W = 0 := by simp [frobInner, P0]
  have hfrob0 : frobNormSq P0 = 0 := by simp [frobNormSq, P0]
  have hrank0 : P0.rank = 0 := Matrix.rank_zero
  refine ⟨?_, ?_, ?_⟩
  · rw [hinner0]
    nlinarith
  · rw [hfrob0]
    positivity
  · rw [hrank0, Nat.cast_zero]
    have hsqpos : 0 < ((1 - ε - τ) / (1 + ε)) ^ 2 :=
      sq_pos_of_ne_zero (div_ne_zero hneg.ne h1eps.ne')
    have hNL : 0 < N / L ^ 2 := div_pos hN (sq_pos_of_pos hL)
    exact mul_pos hsqpos hNL

/-! ## Section 4: Theorem II.4A(2) Core — Repaired `M`-Dependent Split-K Arithmetic -/

/-- The repaired `M`-dependent Split-K phase size `K = ⌊2 M h N / R_*⌋ + 1`. -/
noncomputable def splitK (M h N Rstar : ℝ) : ℕ :=
  Nat.floor (2 * M * h * N / Rstar) + 1

/-- The Theorem II.4A(2) target ratio
`h₀(R_*, M, B) = (1/20) √(R_*/M) exp(-(1/2) B^2 √(2 ln(R_*/M)))`. -/
noncomputable def splitK_h0 (Rstar M B : ℝ) : ℝ :=
  (1 / 20 : ℝ) * Real.sqrt (Rstar / M) *
    Real.exp (-(1 / 2 : ℝ) * B ^ 2 * Real.sqrt (2 * Real.log (Rstar / M)))

/-- Under `h > 1/2`, `1 ≤ R_* ≤ N`, and `1 ≤ M`, the floor argument satisfies
`1 < 2 M h N / R_*`. -/
theorem splitK_arg_gt_one {h Rstar N M : ℝ}
    (hh : (1 / 2 : ℝ) < h) (hR1 : 1 ≤ Rstar) (hRN : Rstar ≤ N) (hM : 1 ≤ M) :
    1 < 2 * M * h * N / Rstar := by
  have hRpos : 0 < Rstar := by linarith
  rw [one_lt_div hRpos]
  have h2h : 1 < 2 * h := by linarith
  have h2Mh : 1 < 2 * M * h := by nlinarith
  nlinarith

/-- **Theorem II.4A(2) Core (`K ≥ 2`):**
Setting `K = ⌊2 M h N / R_*⌋ + 1` guarantees `2 ≤ K`. -/
theorem splitK_ge_two {h Rstar N M : ℝ}
    (hh : (1 / 2 : ℝ) < h) (hR1 : 1 ≤ Rstar) (hRN : Rstar ≤ N) (hM : 1 ≤ M) :
    2 ≤ splitK M h N Rstar := by
  have hgt := splitK_arg_gt_one hh hR1 hRN hM
  have h1 : 1 ≤ Nat.floor (2 * M * h * N / Rstar) := Nat.le_floor (by norm_num; linarith)
  unfold splitK
  omega

/-- Two-sided bracket on `K = ⌊2 M h N / R_*⌋ + 1`:
`2 M h N / R_* < K < 4 M h N / R_*`. -/
theorem splitK_two_sided_bound {h Rstar N M : ℝ}
    (hh : (1 / 2 : ℝ) < h) (hR1 : 1 ≤ Rstar) (hRN : Rstar ≤ N) (hM : 1 ≤ M) :
    2 * M * h * N / Rstar < (splitK M h N Rstar : ℝ) ∧
    (splitK M h N Rstar : ℝ) < 4 * M * h * N / Rstar := by
  have hgt := splitK_arg_gt_one hh hR1 hRN hM
  have hpos : 0 ≤ 2 * M * h * N / Rstar := by linarith
  unfold splitK
  push_cast
  constructor
  · exact Nat.lt_floor_add_one _
  · have hfl : (Nat.floor (2 * M * h * N / Rstar) : ℝ) ≤ 2 * M * h * N / Rstar :=
      Nat.floor_le hpos
    have h4 : 4 * M * h * N / Rstar = 2 * (2 * M * h * N / Rstar) := by ring
    linarith

/-- **Theorem II.4A(2) Core (`2 M h N / K < R_*`):**
Setting `K = ⌊2 M h N / R_*⌋ + 1` strictly guarantees `2 M h N / K < R_*`. -/
theorem splitK_div_lt_Rstar {h Rstar N M : ℝ}
    (hh : (1 / 2 : ℝ) < h) (hR1 : 1 ≤ Rstar) (hRN : Rstar ≤ N) (hM : 1 ≤ M) :
    2 * M * h * N / (splitK M h N Rstar : ℝ) < Rstar := by
  have hRpos : 0 < Rstar := by linarith
  have hK2 : 2 ≤ splitK M h N Rstar := splitK_ge_two hh hR1 hRN hM
  have hKpos : (0 : ℝ) < (splitK M h N Rstar : ℝ) := by positivity
  have hlow := (splitK_two_sided_bound hh hR1 hRN hM).1
  rw [div_lt_iff₀ hRpos] at hlow
  rw [div_lt_iff₀ hKpos]
  linarith

/-- Epoch-rank contradiction bound: if `M < R_* / 2` and `T = ⌈h N / K⌉`, then `T M < R_*`. -/
theorem splitK_epoch_rank_lt_Rstar {h Rstar N M : ℝ}
    (hh : (1 / 2 : ℝ) < h) (hR1 : 1 ≤ Rstar) (hRN : Rstar ≤ N) (hM : 1 ≤ M)
    (hMR : M < Rstar / 2) :
    (Nat.ceil (h * N / (splitK M h N Rstar : ℝ)) : ℝ) * M < Rstar := by
  have hK2 : 2 ≤ splitK M h N Rstar := splitK_ge_two hh hR1 hRN hM
  have hKpos : (0 : ℝ) < (splitK M h N Rstar : ℝ) := by positivity
  have hNpos : 0 < N := by linarith
  have hMpos : 0 < M := by linarith
  have hnonneg : 0 ≤ h * N / (splitK M h N Rstar : ℝ) := by positivity
  have hceil : (Nat.ceil (h * N / (splitK M h N Rstar : ℝ)) : ℝ) <
      h * N / (splitK M h N Rstar : ℝ) + 1 := Nat.ceil_lt_add_one hnonneg
  have hdiv := splitK_div_lt_Rstar hh hR1 hRN hM
  have hstep : (h * N / (splitK M h N Rstar : ℝ)) * M < Rstar / 2 := by
    have heq : (h * N / (splitK M h N Rstar : ℝ)) * M =
        (2 * M * h * N / (splitK M h N Rstar : ℝ)) / 2 := by ring
    rw [heq]
    linarith
  have hmul : (Nat.ceil (h * N / (splitK M h N Rstar : ℝ)) : ℝ) * M <
      (h * N / (splitK M h N Rstar : ℝ) + 1) * M :=
    mul_lt_mul_of_pos_right hceil hMpos
  linarith

/-- **Theorem II.4A(2) Exact `4 / 400 = 1 / 100` Hölder Balance Identity:**
`(4 M h₀^2 / R_*) * exp(B^2 √(2 ln(R_*/M))) = 4 / 400 = 1 / 100`. -/
theorem splitK_holder_balance_exact {Rstar M B : ℝ} (hR : 0 < Rstar) (hM : 0 < M) :
    (4 * M * (splitK_h0 Rstar M B) ^ 2 / Rstar) *
      Real.exp (B ^ 2 * Real.sqrt (2 * Real.log (Rstar / M))) = 1 / 100 := by
  set E : ℝ := B ^ 2 * Real.sqrt (2 * Real.log (Rstar / M))
  have hRM : 0 ≤ Rstar / M := div_nonneg hR.le hM.le
  have hsq : (splitK_h0 Rstar M B) ^ 2 =
      (1 / 400 : ℝ) * (Rstar / M) * Real.exp (-E) := by
    simp only [splitK_h0, mul_pow, Real.sq_sqrt hRM, ← Real.exp_natCast_mul]
    have hE : (2 : ℕ) * (-(1 / 2 : ℝ) * B ^ 2 * Real.sqrt (2 * Real.log (Rstar / M))) = -E := by
      simp only [E, Nat.cast_ofNat]
      ring
    rw [hE]
    norm_num
  rw [hsq]
  have hexp : Real.exp (-E) * Real.exp E = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hMne : M ≠ 0 := hM.ne'
  have hRne : Rstar ≠ 0 := hR.ne'
  calc
    (4 * M * ((1 / 400 : ℝ) * (Rstar / M) * Real.exp (-E)) / Rstar) * Real.exp E
        = (4 / 400 : ℝ) * (M / M) * (Rstar / Rstar) * (Real.exp (-E) * Real.exp E) := by ring
    _ = 1 / 100 := by rw [div_self hMne, div_self hRne, hexp]; norm_num

/-- Exact Hölder exponent optimization at `q_* = √(2 ln(N / K)) / B^2`:
`ln(N / K) / q_* + q_* B^4 / 2 = B^2 √(2 ln(N / K))`. -/
theorem splitK_holder_exponent_opt {x B : ℝ} (hx : 0 < x) (hB : B ≠ 0) :
    let qstar := Real.sqrt (2 * x) / B ^ 2
    x / qstar + qstar * B ^ 4 / 2 = B ^ 2 * Real.sqrt (2 * x) := by
  intro qstar
  have hsqpos : 0 < Real.sqrt (2 * x) := Real.sqrt_pos.mpr (by linarith)
  have hsqne : Real.sqrt (2 * x) ≠ 0 := hsqpos.ne'
  have hB2ne : B ^ 2 ≠ 0 := pow_ne_zero 2 hB
  have hsq2 : Real.sqrt (2 * x) ^ 2 = 2 * x := Real.sq_sqrt (by linarith)
  simp only [qstar]
  field_simp [hsqne, hB2ne]
  rw [mul_comm x 2, hsq2]
  ring

/-- Under `M ≤ R_* exp(-B^4 - 4)` and `h < h₀(R_*, M, B)`, we have `K / N < exp(-B^4 / 2)`,
hence `B^4 / 2 < ln(N / K)` and (for `B ≠ 0`) the optimal Hölder exponent satisfies
`q_* = √(2 ln(N / K)) / B^2 > 1`. -/
theorem splitK_qstar_gt_one {h Rstar N M B : ℝ}
    (hh : (1 / 2 : ℝ) < h)
    (hR1 : 1 ≤ Rstar)
    (hRN : Rstar ≤ N)
    (hM : 1 ≤ M)
    (hMR_exp : M ≤ Rstar * Real.exp (-(B ^ 4) - 4))
    (hh_lt : h < splitK_h0 Rstar M B)
    (hB : B ≠ 0) :
    let K : ℕ := splitK M h N Rstar
    B ^ 4 / 2 < Real.log (N / (K : ℝ)) ∧
    1 < Real.sqrt (2 * Real.log (N / (K : ℝ))) / B ^ 2 := by
  intro K
  have hRpos : 0 < Rstar := by linarith
  have hNpos : 0 < N := by linarith
  have hMpos : 0 < M := by linarith
  have hK2 : 2 ≤ K := splitK_ge_two hh hR1 hRN hM
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  have hK_upper : (K : ℝ) < 4 * M * h * N / Rstar := (splitK_two_sided_bound hh hR1 hRN hM).2
  have hK_div_N : (K : ℝ) / N < 4 * M * h / Rstar := by
    rw [div_lt_iff₀ hNpos]
    calc
      (K : ℝ) < 4 * M * h * N / Rstar := hK_upper
      _ = 4 * M * h / Rstar * N := by ring
  have hexp_le1 : Real.exp (-(1 / 2 : ℝ) * B ^ 2 * Real.sqrt (2 * Real.log (Rstar / M))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have h1 : 0 ≤ (1 / 2 : ℝ) * B ^ 2 * Real.sqrt (2 * Real.log (Rstar / M)) := by positivity
    linarith
  have hh0_le : splitK_h0 Rstar M B ≤ (1 / 20 : ℝ) * Real.sqrt (Rstar / M) := by
    unfold splitK_h0
    have hpre : 0 ≤ (1 / 20 : ℝ) * Real.sqrt (Rstar / M) := by positivity
    nlinarith
  have h4M_pos : 0 < 4 * M / Rstar := div_pos (by linarith) hRpos
  have hKN_sqrt : (K : ℝ) / N < (1 / 5 : ℝ) * Real.sqrt (M / Rstar) := by
    have hstep1 : (K : ℝ) / N < 4 * M * ((1 / 20 : ℝ) * Real.sqrt (Rstar / M)) / Rstar := by
      have h1 : 4 * M * h / Rstar < 4 * M * splitK_h0 Rstar M B / Rstar := by
        have := mul_lt_mul_of_pos_left hh_lt h4M_pos
        linarith [show (4 * M / Rstar) * h = 4 * M * h / Rstar by ring,
          show (4 * M / Rstar) * splitK_h0 Rstar M B = 4 * M * splitK_h0 Rstar M B / Rstar by ring]
      have h2 : 4 * M * splitK_h0 Rstar M B / Rstar ≤
          4 * M * ((1 / 20 : ℝ) * Real.sqrt (Rstar / M)) / Rstar := by
        have := mul_le_mul_of_nonneg_left hh0_le h4M_pos.le
        linarith [show (4 * M / Rstar) * splitK_h0 Rstar M B =
            4 * M * splitK_h0 Rstar M B / Rstar by ring,
          show (4 * M / Rstar) * ((1 / 20 : ℝ) * Real.sqrt (Rstar / M)) =
            4 * M * ((1 / 20 : ℝ) * Real.sqrt (Rstar / M)) / Rstar by ring]
      exact lt_of_lt_of_le (lt_trans hK_div_N h1) h2
    have hsimp : 4 * M * ((1 / 20 : ℝ) * Real.sqrt (Rstar / M)) / Rstar =
        (1 / 5 : ℝ) * Real.sqrt (M / Rstar) := by
      rw [Real.sqrt_div hRpos.le, Real.sqrt_div hMpos.le]
      have hsqM : Real.sqrt M ^ 2 = M := Real.sq_sqrt hMpos.le
      have hsqR : Real.sqrt Rstar ^ 2 = Rstar := Real.sq_sqrt hRpos.le
      have hsqM_ne : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr hMpos).ne'
      have hsqR_ne : Real.sqrt Rstar ≠ 0 := (Real.sqrt_pos.mpr hRpos).ne'
      field_simp [hRpos.ne', hsqM_ne, hsqR_ne]
      nlinarith
    rwa [hsimp] at hstep1
  have hMR_div : M / Rstar ≤ Real.exp (-(B ^ 4) - 4) := (div_le_iff₀ hRpos).mpr (by linarith)
  have hsqrt_MR : Real.sqrt (M / Rstar) ≤ Real.exp (-(B ^ 4) / 2 - 2) := by
    have h1 : Real.sqrt (M / Rstar) ≤ Real.sqrt (Real.exp (-(B ^ 4) - 4)) :=
      Real.sqrt_le_sqrt hMR_div
    have h2 : Real.sqrt (Real.exp (-(B ^ 4) - 4)) = Real.exp (-(B ^ 4) / 2 - 2) := by
      rw [← Real.exp_half]
      congr 1
      ring
    rwa [h2] at h1
  have hKN_exp : (K : ℝ) / N < Real.exp (-(B ^ 4) / 2) := by
    have h1 : Real.exp (-(B ^ 4) / 2 - 2) ≤ Real.exp (-(B ^ 4) / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : (1 / 5 : ℝ) * Real.sqrt (M / Rstar) < Real.exp (-(B ^ 4) / 2) := by
      have hpos : 0 < Real.exp (-(B ^ 4) / 2) := Real.exp_pos _
      nlinarith
    exact lt_trans hKN_sqrt h2
  have hexp_lt_NK : Real.exp (B ^ 4 / 2) < N / (K : ℝ) := by
    have hinv : (Real.exp (-(B ^ 4) / 2))⁻¹ < ((K : ℝ) / N)⁻¹ :=
      inv_strictAnti₀ (div_pos hKpos hNpos) hKN_exp
    rw [← Real.exp_neg, inv_div] at hinv
    have hneg : -(-(B ^ 4) / 2) = B ^ 4 / 2 := by ring
    rwa [hneg] at hinv
  have hlog : B ^ 4 / 2 < Real.log (N / (K : ℝ)) := by
    have h := Real.log_lt_log (Real.exp_pos _) hexp_lt_NK
    rwa [Real.log_exp] at h
  refine ⟨hlog, ?_⟩
  have hB2_pos : 0 < B ^ 2 := sq_pos_of_ne_zero hB
  rw [one_lt_div hB2_pos]
  have hsq : (B ^ 2) ^ 2 < 2 * Real.log (N / (K : ℝ)) := by nlinarith
  have := Real.lt_sqrt_of_sq_lt hsq
  exact this

/-- **Theorem II.4A(2) Complete Split-K Contradiction Arithmetic Step:**
Under `h > 1/2`, `1 ≤ R_* ≤ N`, `1 ≤ M`, `M ≤ R_* exp(-B^4 - 4)`, and the contradiction
assumption `h < h₀(R_*, M, B)`, setting `K = ⌊2 M h N / R_*⌋ + 1` satisfies:
1. `2 ≤ K` and `2 M h N / K < R_*`,
2. `⌈h N / K⌉ * M < R_*` (strictly below the rank floor),
3. `N / K < R_* / M` (paired with `splitK_qstar_gt_one` giving `q_* > 1`),
4. `h * (K / N) * exp(B^2 √(2 ln(N / K))) < 1 / 100` (the strict `4/400 = 0.01` Hölder bound). -/
theorem thm_II4A2_splitK_contradiction_step {h Rstar N M B : ℝ}
    (hh : (1 / 2 : ℝ) < h)
    (hR1 : 1 ≤ Rstar)
    (hRN : Rstar ≤ N)
    (hM : 1 ≤ M)
    (hMR_exp : M ≤ Rstar * Real.exp (-(B ^ 4) - 4))
    (hh_lt : h < splitK_h0 Rstar M B) :
    let K : ℕ := splitK M h N Rstar
    2 ≤ K ∧
    2 * M * h * N / (K : ℝ) < Rstar ∧
    (Nat.ceil (h * N / (K : ℝ)) : ℝ) * M < Rstar ∧
    N / (K : ℝ) < Rstar / M ∧
    h * ((K : ℝ) / N) * Real.exp (B ^ 2 * Real.sqrt (2 * Real.log (N / (K : ℝ)))) < 1 / 100 := by
  intro K
  have hRpos : 0 < Rstar := by linarith
  have hNpos : 0 < N := by linarith
  have hMpos : 0 < M := by linarith
  have hK2 : 2 ≤ K := splitK_ge_two hh hR1 hRN hM
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  have hdiv : 2 * M * h * N / (K : ℝ) < Rstar := splitK_div_lt_Rstar hh hR1 hRN hM
  have hexp_half : Real.exp (-(B ^ 4) - 4) < 1 / 2 := by
    have hle : -(B ^ 4) - 4 ≤ -4 := by nlinarith [sq_nonneg (B ^ 2)]
    have h1 : Real.exp (-(B ^ 4) - 4) ≤ Real.exp (-4) := Real.exp_le_exp.mpr hle
    have h2 : (2 : ℝ) < Real.exp 4 := by
      have := Real.add_one_lt_exp (by norm_num : (4 : ℝ) ≠ 0)
      linarith
    have h3 : Real.exp (-4) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 4) (by norm_num)]
      linarith
    exact lt_of_le_of_lt h1 h3
  have hMR_half : M < Rstar / 2 := by nlinarith
  have hTM : (Nat.ceil (h * N / (K : ℝ)) : ℝ) * M < Rstar :=
    splitK_epoch_rank_lt_Rstar hh hR1 hRN hM hMR_half
  have hNK_lt : N / (K : ℝ) < Rstar / M := by
    rw [div_lt_div_iff₀ hKpos hMpos]
    have h2h : 1 < 2 * h := by linarith
    have h1 : 2 * M * h * N < Rstar * (K : ℝ) := (div_lt_iff₀ hKpos).mp hdiv
    have hMN : M * N < 2 * M * h * N := by
      have hposMN : 0 < M * N := mul_pos hMpos hNpos
      nlinarith
    linarith
  have hK_upper : (K : ℝ) < 4 * M * h * N / Rstar := (splitK_two_sided_bound hh hR1 hRN hM).2
  have hK_div_N : (K : ℝ) / N < 4 * M * h / Rstar := by
    rw [div_lt_iff₀ hNpos]
    calc
      (K : ℝ) < 4 * M * h * N / Rstar := hK_upper
      _ = 4 * M * h / Rstar * N := by ring
  have hlog_lt : Real.log (N / (K : ℝ)) < Real.log (Rstar / M) :=
    Real.log_lt_log (div_pos hNpos hKpos) hNK_lt
  have hsqrt_le :
      Real.sqrt (2 * Real.log (N / (K : ℝ))) ≤ Real.sqrt (2 * Real.log (Rstar / M)) :=
    Real.sqrt_le_sqrt (by linarith)
  have hexp_le :
      Real.exp (B ^ 2 * Real.sqrt (2 * Real.log (N / (K : ℝ)))) ≤
        Real.exp (B ^ 2 * Real.sqrt (2 * Real.log (Rstar / M))) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsqrt_le (sq_nonneg B))
  have hh_pos : 0 < h := by linarith
  have hh0_pos : 0 < splitK_h0 Rstar M B := lt_trans hh_pos hh_lt
  have hh_sq : h ^ 2 < (splitK_h0 Rstar M B) ^ 2 := by nlinarith
  have h4M : 0 < 4 * M / Rstar := div_pos (by linarith) hRpos
  have hpref : h * ((K : ℝ) / N) < 4 * M * (splitK_h0 Rstar M B) ^ 2 / Rstar := by
    calc
      h * ((K : ℝ) / N) < h * (4 * M * h / Rstar) :=
        mul_lt_mul_of_pos_left hK_div_N hh_pos
      _ = (4 * M / Rstar) * h ^ 2 := by ring
      _ < (4 * M / Rstar) * (splitK_h0 Rstar M B) ^ 2 :=
        mul_lt_mul_of_pos_left hh_sq h4M
      _ = 4 * M * (splitK_h0 Rstar M B) ^ 2 / Rstar := by ring
  have hfinal :
      h * ((K : ℝ) / N) * Real.exp (B ^ 2 * Real.sqrt (2 * Real.log (N / (K : ℝ)))) < 1 / 100 := by
    calc
      h * ((K : ℝ) / N) * Real.exp (B ^ 2 * Real.sqrt (2 * Real.log (N / (K : ℝ))))
          ≤ h * ((K : ℝ) / N) * Real.exp (B ^ 2 * Real.sqrt (2 * Real.log (Rstar / M))) :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ < (4 * M * (splitK_h0 Rstar M B) ^ 2 / Rstar) *
            Real.exp (B ^ 2 * Real.sqrt (2 * Real.log (Rstar / M))) :=
        mul_lt_mul_of_pos_right hpref (Real.exp_pos _)
      _ = 1 / 100 := splitK_holder_balance_exact hRpos hMpos
  exact ⟨hK2, hdiv, hTM, hNK_lt, hfinal⟩

end AttentionBounds
