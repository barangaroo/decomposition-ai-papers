import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Part III: Hypercube Softmax Rigidity, Hypergeometric Cancellation, and Unitary Hadamard Shift

Self-contained Mathlib v4.37 formalization of the core mathematical theorems from Part III of
*Memory-Traffic, Factorization-Rank and Streaming-Memory Lower Bounds for Softmax Attention*
(`paper/manuscript.tex`).

All proofs are 100% self-contained in Mathlib (zero `sorry`, zero `admit`, zero custom axioms,
zero paper-claim hypothesis structures).

## Main results

1. **Theorem III.1A (Hypercube Softmax Partition, Diagonal, Row-`ℓ₁`, Row-`ℓ₂²`, and `ℓ_∞` Error):**
   - `theorem3_1A_hypercube_partition_eq`:
     `∑ y : Fin w → Bool, exp(α²(w - 2 d_H(x, y))) = exp(α² w) (1 + exp(-2 α²))^w`.
   - `theorem3_1A_hypercube_softmax_diag`: `P_{x, x} = (1 + exp(-2 α²))⁻ʷ`.
   - `theorem3_1A_hypercube_softmax_diag_lower`: `1 - w exp(-2 α²) ≤ P_{x, x}`.
   - `theorem3_1A_hypercube_softmax_row_l1`: `‖P_x - e_x‖₁ = 2 (1 - (1 + exp(-2 α²))⁻ʷ)`.
   - `theorem3_1A_hypercube_softmax_row_l2_sq`:
     `∑ y, P_{x, y}² = (1 + exp(-4 α²))^w / (1 + exp(-2 α²))^(2w)`.
   - `theorem3_1A_perm_softmax_value_linf`: `|(P V)_x - (Π⁻¹ V)_x| ≤ 1 - (1 + exp(-2 α²))⁻ʷ`.
2. **Theorem III.1B Core (Hypergeometric Cancellation & Adaptive Streaming Epoch Bound):**
   - `theorem3_1B_binomial_descFactorial_le`: `∑_{r=0}^k C(k, r) m^{r̲} ≤ (m + 1)^k`.
   - `theorem3_1B_hypergeom_cancellation_eq` & `theorem3_1B_hypergeom_cancellation_le`:
     exact cancellation of `(N - m)^{(k - r)̲}` and upper bound `((m + 1)/(N - k + 1))^k`.
   - `theorem3_1B_single_state_lt_pow_two` & `theorem3_1B_union_bound_quarter`:
     per-state success `< 2⁻ᵏ` and `2^S`-state union bound `< 1/4`.
   - `theorem3_1B_finite_state_union_bound` & `theorem3_1B_epoch_counting_expectation`:
     `E[T_row] ≥ (5/12) ⌊N/(S + 2)⌋ (⌊N/4⌋ - 1)`.
3. **Theorem III.6 Core (Unitary Walsh–Hadamard Shift & Sparse-Term Addendum):**
   - `theorem3_6_walshHadamard_orthogonality_int` & `theorem3_6_walshHadamard_orthogonality_real`:
     `H_n H_nᵀ = 2^n I`.
   - `theorem3_6_walshHadamardUnitary_preserves_frobenius`:
     `‖2^(-n/2) H_n A‖_F² = ‖A‖_F²`.
   - `theorem3_6_walshHadamard_scaled_transfer`:
     left-multiplication by `2⁻ⁿ H_n` shifts `(2⁻ᵇ ℤ, 2^q ℤ) ↦ (2⁻⁽ᵇ⁺ⁿ⁾ ℤ, 2^(q - n) ℤ)`,
     preserves rank, scales `‖E'‖_F² = 2⁻ⁿ ‖E‖_F²`, and keeps `(b + n) + (q - n) = b + q`.
   - `theorem3_6_sparse_addendum_cond_iff`, `theorem3_6_sparse_addendum_denom_pos`,
     and `theorem3_6_sparse_row_deletion_frob`:
     exact sparse-term addendum denominator condition `ε' √(N / (N - k)) < 1` and row deletion.
-/

namespace AttentionBounds.Part3

open Matrix Finset BigOperators

/-! ## Section 1: Theorem III.1A — Hypercube Softmax Diagonal & Row-`ℓ₁` Identity -/

/-- Bipolar sign encoding `false ↦ -1`, `true ↦ +1` on `Bool`. -/
def hypercubeSign (b : Bool) : ℝ :=
  if b then 1 else -1

/-- Hamming distance between two Boolean vectors of length `w`. -/
def hammingDistBool {w : ℕ} (x y : Fin w → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin w ↦ x i ≠ y i).card

@[simp]
lemma hammingDistBool_self {w : ℕ} (x : Fin w → Bool) : hammingDistBool x x = 0 := by
  simp [hammingDistBool]

lemma hypercubeSign_mul_self (b : Bool) : hypercubeSign b * hypercubeSign b = 1 := by
  cases b <;> norm_num [hypercubeSign]

lemma hypercubeSign_mul_eq (a b : Bool) :
    hypercubeSign a * hypercubeSign b = if a = b then 1 else -1 := by
  cases a <;> cases b <;> norm_num [hypercubeSign]

/-- Coordinatewise inner product on the scaled hypercube `α · {-1, +1}^w` equals
`α² (w - 2 d_H(x, y))`. -/
theorem hypercube_inner_eq_hamming {w : ℕ} (α : ℝ) (x y : Fin w → Bool) :
    ∑ i : Fin w, (α * hypercubeSign (x i)) * (α * hypercubeSign (y i)) =
      α ^ 2 * ((w : ℝ) - 2 * (hammingDistBool x y : ℝ)) := by
  have hcoord : ∀ i : Fin w,
      (α * hypercubeSign (x i)) * (α * hypercubeSign (y i)) =
        α ^ 2 * (1 - 2 * (if x i ≠ y i then (1 : ℝ) else 0)) := fun i ↦ by
    rw [show (α * hypercubeSign (x i)) * (α * hypercubeSign (y i)) =
        α ^ 2 * (hypercubeSign (x i) * hypercubeSign (y i)) by ring]
    rw [hypercubeSign_mul_eq]
    by_cases h : x i = y i
    · simp [h]
    · simp [h]; ring
  simp_rw [hcoord, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_boole]
  rfl

/-- Partition function of the hypercube softmax row at vertex `x : Fin w → Bool`. -/
noncomputable def hypercubePartition (w : ℕ) (α : ℝ) (x : Fin w → Bool) : ℝ :=
  ∑ y : Fin w → Bool, Real.exp (α ^ 2 * ((w : ℝ) - 2 * (hammingDistBool x y : ℝ)))

/-- **Theorem III.1A (Exact Hypercube Partition Factorization).**
For every `w : ℕ`, `α : ℝ`, and `x : Fin w → Bool`,
`∑ y, exp(α² (w - 2 d_H(x, y))) = exp(α² w) (1 + exp(-2 α²))^w`. -/
theorem theorem3_1A_hypercube_partition_eq (w : ℕ) (α : ℝ) (x : Fin w → Bool) :
    hypercubePartition w α x =
      Real.exp (α ^ 2 * (w : ℝ)) * (1 + Real.exp (-2 * α ^ 2)) ^ w := by
  unfold hypercubePartition
  have hexp_prod : ∀ y : Fin w → Bool,
      Real.exp (α ^ 2 * ((w : ℝ) - 2 * (hammingDistBool x y : ℝ))) =
        ∏ i : Fin w, Real.exp (α ^ 2 * (if x i = y i then 1 else -1)) := fun y ↦ by
    rw [← Real.exp_sum]
    congr 1
    rw [← hypercube_inner_eq_hamming]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (α * hypercubeSign (x i)) * (α * hypercubeSign (y i)) =
        α ^ 2 * (hypercubeSign (x i) * hypercubeSign (y i)) by ring, hypercubeSign_mul_eq]
  simp_rw [hexp_prod]
  have hpi :
      ∑ y : Fin w → Bool, ∏ i : Fin w, Real.exp (α ^ 2 * (if x i = y i then 1 else -1)) =
        ∏ i : Fin w, ∑ b : Bool, Real.exp (α ^ 2 * (if x i = b then 1 else -1)) := by
    have h := Finset.prod_univ_sum (t := fun _ : Fin w ↦ (Finset.univ : Finset Bool))
      (f := fun i b ↦ Real.exp (α ^ 2 * (if x i = b then 1 else -1)))
    rw [Fintype.piFinset_univ] at h
    exact h.symm
  rw [hpi]
  have hfactor : ∀ i : Fin w,
      ∑ b : Bool, Real.exp (α ^ 2 * (if x i = b then 1 else -1)) =
        Real.exp (α ^ 2) * (1 + Real.exp (-2 * α ^ 2)) := fun i ↦ by
    have hbool : ∑ b : Bool, Real.exp (α ^ 2 * (if x i = b then 1 else -1)) =
        Real.exp (α ^ 2) + Real.exp (-α ^ 2) := by
      cases hx : x i
      · simp [add_comm]
      · simp
    rw [hbool, mul_add, mul_one, ← Real.exp_add]
    congr 2
    ring
  simp_rw [hfactor]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, ← Real.exp_natCast_mul]
  congr 2
  ring

lemma hypercubePartition_pos (w : ℕ) (α : ℝ) (x : Fin w → Bool) :
    0 < hypercubePartition w α x := by
  rw [theorem3_1A_hypercube_partition_eq]
  positivity

/-- Softmax probability matrix on the Boolean hypercube `Fin w → Bool`. -/
noncomputable def hypercubeSoftmax (w : ℕ) (α : ℝ) (x y : Fin w → Bool) : ℝ :=
  Real.exp (α ^ 2 * ((w : ℝ) - 2 * (hammingDistBool x y : ℝ))) / hypercubePartition w α x

lemma hypercubeSoftmax_nonneg (w : ℕ) (α : ℝ) (x y : Fin w → Bool) :
    0 ≤ hypercubeSoftmax w α x y := by
  unfold hypercubeSoftmax
  exact div_nonneg (Real.exp_pos _).le (hypercubePartition_pos w α x).le

lemma hypercubeSoftmax_sum_eq_one (w : ℕ) (α : ℝ) (x : Fin w → Bool) :
    ∑ y : Fin w → Bool, hypercubeSoftmax w α x y = 1 := by
  unfold hypercubeSoftmax
  rw [← Finset.sum_div]
  exact div_self (hypercubePartition_pos w α x).ne'

/-- **Theorem III.1A (Exact Hypercube Softmax Diagonal Identity).**
For every `w : ℕ`, `α : ℝ`, and `x : Fin w → Bool`,
`P_{x, x} = ((1 + exp(-2 α²))^w)⁻¹`. -/
theorem theorem3_1A_hypercube_softmax_diag (w : ℕ) (α : ℝ) (x : Fin w → Bool) :
    hypercubeSoftmax w α x x = ((1 + Real.exp (-2 * α ^ 2)) ^ w)⁻¹ := by
  unfold hypercubeSoftmax
  rw [hammingDistBool_self, theorem3_1A_hypercube_partition_eq]
  simp only [Nat.cast_zero, mul_zero, sub_zero]
  rw [div_mul_eq_div_div, div_self (Real.exp_pos _).ne', one_div]

lemma hypercubeSoftmax_diag_le_one (w : ℕ) (α : ℝ) (x : Fin w → Bool) :
    hypercubeSoftmax w α x x ≤ 1 := by
  rw [theorem3_1A_hypercube_softmax_diag]
  have hbase : (1 : ℝ) ≤ 1 + Real.exp (-2 * α ^ 2) := by
    linarith [Real.exp_pos (-2 * α ^ 2)]
  have hpow : (1 : ℝ) ≤ (1 + Real.exp (-2 * α ^ 2)) ^ w := one_le_pow₀ hbase
  exact inv_le_one_of_one_le₀ hpow

/-- **Theorem III.1A (Bernoulli Lower Bound on the Hypercube Softmax Diagonal).**
For every `w : ℕ`, `α : ℝ`, and `x : Fin w → Bool`,
`1 - w exp(-2 α²) ≤ P_{x, x}`. -/
theorem theorem3_1A_hypercube_softmax_diag_lower (w : ℕ) (α : ℝ) (x : Fin w → Bool) :
    1 - (w : ℝ) * Real.exp (-2 * α ^ 2) ≤ hypercubeSoftmax w α x x := by
  rw [theorem3_1A_hypercube_softmax_diag]
  set t : ℝ := Real.exp (-2 * α ^ 2)
  have ht_pos : 0 < t := Real.exp_pos _
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · by_cases ht1 : t ≤ 1
    · have hinv : 1 - t ≤ (1 + t)⁻¹ := by
        rw [← one_div, le_div_iff₀ (by linarith)]
        nlinarith
      have hpow1 : (1 - t) ^ w ≤ ((1 + t) ^ w)⁻¹ := by
        rw [← inv_pow]
        exact pow_le_pow_left₀ (by linarith) hinv w
      have hbern : 1 + (w : ℝ) * (-t) ≤ (1 + (-t)) ^ w :=
        one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -t) w
      have hbern' : 1 - (w : ℝ) * t ≤ (1 - t) ^ w := by
        simpa [sub_eq_add_neg, mul_neg] using hbern
      exact hbern'.trans hpow1
    · push Not at ht1
      have hw1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hw
      have hneg : 1 - (w : ℝ) * t ≤ 0 := by nlinarith
      have hpos : (0 : ℝ) ≤ ((1 + t) ^ w)⁻¹ := by positivity
      exact hneg.trans hpos

/-- **Theorem III.1A (Exact Hypercube Softmax Row-`ℓ₁` Distance).**
For every `w : ℕ`, `α : ℝ`, and `x : Fin w → Bool`,
`∑ y, |P_{x, y} - e_{x, y}| = 2 (1 - (1 + exp(-2 α²))⁻ʷ)`. -/
theorem theorem3_1A_hypercube_softmax_row_l1 (w : ℕ) (α : ℝ) (x : Fin w → Bool) :
    ∑ y : Fin w → Bool, |hypercubeSoftmax w α x y - (if y = x then 1 else 0)| =
      2 * (1 - ((1 + Real.exp (-2 * α ^ 2)) ^ w)⁻¹) := by
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun y : Fin w → Bool ↦ |hypercubeSoftmax w α x y - (if y = x then 1 else 0)|)
    (Finset.mem_univ x)
  rw [← hsplit]
  have hdiag : |hypercubeSoftmax w α x x - (if x = x then 1 else 0)| =
      1 - hypercubeSoftmax w α x x := by
    simp only [↓reduceIte]
    rw [abs_of_nonpos (sub_nonpos.mpr (hypercubeSoftmax_diag_le_one w α x)), neg_sub]
  have hoff : ∑ y ∈ Finset.univ.erase x,
        |hypercubeSoftmax w α x y - (if y = x then 1 else 0)| =
      ∑ y ∈ Finset.univ.erase x, hypercubeSoftmax w α x y := by
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hne : y ≠ x := Finset.ne_of_mem_erase hy
    simp only [hne, ↓reduceIte, sub_zero, abs_of_nonneg (hypercubeSoftmax_nonneg w α x y)]
  have hsum_off : ∑ y ∈ Finset.univ.erase x, hypercubeSoftmax w α x y =
      1 - hypercubeSoftmax w α x x := by
    have htot := Finset.add_sum_erase Finset.univ
      (fun y : Fin w → Bool ↦ hypercubeSoftmax w α x y) (Finset.mem_univ x)
    rw [hypercubeSoftmax_sum_eq_one] at htot
    linarith
  rw [hdiag, hoff, hsum_off, theorem3_1A_hypercube_softmax_diag]
  ring

/-- **Theorem III.1A (Exact Hypercube Softmax Row-`ℓ₂²` Sum).**
For every `w : ℕ`, `α : ℝ`, and `x : Fin w → Bool`,
`∑ y, P_{x, y}² = (1 + exp(-4 α²))^w / (1 + exp(-2 α²))^(2 w)`. -/
theorem theorem3_1A_hypercube_softmax_row_l2_sq (w : ℕ) (α : ℝ) (x : Fin w → Bool) :
    ∑ y : Fin w → Bool, (hypercubeSoftmax w α x y) ^ 2 =
      (1 + Real.exp (-4 * α ^ 2)) ^ w / (1 + Real.exp (-2 * α ^ 2)) ^ (2 * w) := by
  have hterm : ∀ y : Fin w → Bool, (hypercubeSoftmax w α x y) ^ 2 =
      Real.exp ((Real.sqrt 2 * α) ^ 2 * ((w : ℝ) - 2 * (hammingDistBool x y : ℝ))) /
        (hypercubePartition w α x) ^ 2 := fun y ↦ by
    unfold hypercubeSoftmax
    rw [div_pow, ← Real.exp_natCast_mul]
    congr 2
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  simp_rw [hterm, ← Finset.sum_div]
  change hypercubePartition w (Real.sqrt 2 * α) x / (hypercubePartition w α x) ^ 2 = _
  rw [theorem3_1A_hypercube_partition_eq w (Real.sqrt 2 * α) x,
    theorem3_1A_hypercube_partition_eq w α x]
  have hsq : (Real.sqrt 2 * α) ^ 2 = 2 * α ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hsq]
  have hden : (Real.exp (α ^ 2 * (w : ℝ)) * (1 + Real.exp (-2 * α ^ 2)) ^ w) ^ 2 =
      Real.exp (2 * α ^ 2 * (w : ℝ)) * (1 + Real.exp (-2 * α ^ 2)) ^ (2 * w) := by
    rw [mul_pow, ← Real.exp_natCast_mul, ← pow_mul, mul_comm w 2]
    congr 2; push_cast; ring
  rw [hden, show -2 * (2 * α ^ 2) = -4 * α ^ 2 by ring,
    mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-- **Theorem III.1A (Permutation Embedding Output `ℓ_∞` Error Bound).**
For any permutation `π` of `Fin w → Bool` and any value vector `v` with entries in `[0, 1]`,
`|(P_π v)_x - v_{π⁻¹ x}| ≤ 1 - (1 + exp(-2 α²))⁻ʷ`. -/
theorem theorem3_1A_perm_softmax_value_linf (w : ℕ) (α : ℝ)
    (π : Equiv.Perm (Fin w → Bool)) (v : (Fin w → Bool) → ℝ)
    (hv : ∀ y, 0 ≤ v y ∧ v y ≤ 1) (x : Fin w → Bool) :
    |∑ y : Fin w → Bool, hypercubeSoftmax w α x (π y) * v y - v (π.symm x)| ≤
      1 - ((1 + Real.exp (-2 * α ^ 2)) ^ w)⁻¹ := by
  have hsum1 : ∑ y : Fin w → Bool, hypercubeSoftmax w α x (π y) = 1 := by
    rw [Equiv.sum_comp π (fun z ↦ hypercubeSoftmax w α x z)]
    exact hypercubeSoftmax_sum_eq_one w α x
  have hdiff : ∑ y : Fin w → Bool, hypercubeSoftmax w α x (π y) * v y - v (π.symm x) =
      ∑ y : Fin w → Bool, hypercubeSoftmax w α x (π y) * (v y - v (π.symm x)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, one_mul]
  rw [hdiff]
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun y : Fin w → Bool ↦ hypercubeSoftmax w α x (π y) * (v y - v (π.symm x)))
    (Finset.mem_univ (π.symm x))
  rw [← hsplit, sub_self, mul_zero, zero_add]
  calc
    |∑ y ∈ Finset.univ.erase (π.symm x),
        hypercubeSoftmax w α x (π y) * (v y - v (π.symm x))|
        ≤ ∑ y ∈ Finset.univ.erase (π.symm x),
            |hypercubeSoftmax w α x (π y) * (v y - v (π.symm x))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y ∈ Finset.univ.erase (π.symm x), hypercubeSoftmax w α x (π y) := by
          refine Finset.sum_le_sum fun y _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hypercubeSoftmax_nonneg w α x (π y))]
          have hvb : |v y - v (π.symm x)| ≤ 1 := by
            rw [abs_le]
            constructor <;> linarith [(hv y).1, (hv y).2, (hv (π.symm x)).1, (hv (π.symm x)).2]
          calc
            hypercubeSoftmax w α x (π y) * |v y - v (π.symm x)|
                ≤ hypercubeSoftmax w α x (π y) * 1 :=
                  mul_le_mul_of_nonneg_left hvb (hypercubeSoftmax_nonneg w α x (π y))
            _ = hypercubeSoftmax w α x (π y) := mul_one _
    _ = 1 - ((1 + Real.exp (-2 * α ^ 2)) ^ w)⁻¹ := by
          have htot := Finset.add_sum_erase Finset.univ
            (fun y : Fin w → Bool ↦ hypercubeSoftmax w α x (π y)) (Finset.mem_univ (π.symm x))
          rw [hsum1, Equiv.apply_symm_apply, theorem3_1A_hypercube_softmax_diag] at htot
          linarith

/-! ## Section 2: Theorem III.1B Core — Hypergeometric Cancellation & Epoch Counting -/

/-- Lower bound on the falling factorial: for `k ≤ N`, `(N - k + 1)^k ≤ N^{k̲}`. -/
theorem theorem3_1B_descFactorial_lower {N k : ℕ} (hk : k ≤ N) :
    (N - k + 1) ^ k ≤ N.descFactorial k := by
  rw [Nat.descFactorial_eq_prod_range]
  calc
    (N - k + 1) ^ k = ∏ _i ∈ Finset.range k, (N - k + 1) := by simp
    _ ≤ ∏ i ∈ Finset.range k, (N - i) := by
          refine Finset.prod_le_prod fun i hi ↦ ?_
          have hi_lt : i < k := Finset.mem_range.mp hi
          omega

/-- **Theorem III.1B Core (Falling-Factorial Binomial Inequality).**
For all `k, m : ℕ`, `∑_{r=0}^k C(k, r) m^{r̲} ≤ (m + 1)^k`. -/
theorem theorem3_1B_binomial_descFactorial_le (k m : ℕ) :
    ∑ r ∈ Finset.range (k + 1), Nat.choose k r * m.descFactorial r ≤ (m + 1) ^ k := by
  calc
    ∑ r ∈ Finset.range (k + 1), Nat.choose k r * m.descFactorial r
        ≤ ∑ r ∈ Finset.range (k + 1), Nat.choose k r * m ^ r := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          exact Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow m r)
    _ = (m + 1) ^ k := by
          rw [add_pow]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp [mul_comm]

/-- **Theorem III.1B Core (Exact Hypergeometric Cancellation Identity).**
For `m + k ≤ N`, multiplying each hypergeometric probability
`C(k, r) m^{r̲} (N - m)^{(k - r)̲} / N^{k̲}` by the unqueried-leaf matching bound
`1 / (N - m)^{(k - r)̲}` cancels `(N - m)^{(k - r)̲}` identically. -/
theorem theorem3_1B_hypergeom_cancellation_eq {N k m : ℕ} (hmk : m + k ≤ N) :
    ∑ r ∈ Finset.range (k + 1),
        (((Nat.choose k r * m.descFactorial r * (N - m).descFactorial (k - r) : ℕ) : ℝ) /
          (N.descFactorial k : ℝ)) *
        (((N - m).descFactorial (k - r) : ℝ)⁻¹) =
      ((∑ r ∈ Finset.range (k + 1), Nat.choose k r * m.descFactorial r : ℕ) : ℝ) /
        (N.descFactorial k : ℝ) := by
  rw [Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hkr : k - r ≤ N - m := by omega
  have hpos_nat : 0 < (N - m).descFactorial (k - r) := Nat.descFactorial_pos.mpr hkr
  have hne : ((N - m).descFactorial (k - r) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos_nat.ne'
  push_cast
  field_simp [hne]

/-- **Theorem III.1B Core (Hypergeometric Upper Bound).**
For `k ≤ N` and any `m : ℕ`,
`(1 / N^{k̲}) ∑_{r=0}^k C(k, r) m^{r̲} ≤ ((m + 1) / (N - k + 1))^k`. -/
theorem theorem3_1B_hypergeom_cancellation_le {N k m : ℕ} (hk : k ≤ N) :
    ((∑ r ∈ Finset.range (k + 1), Nat.choose k r * m.descFactorial r : ℕ) : ℝ) /
        (N.descFactorial k : ℝ) ≤
      ((m + 1 : ℝ) / ((N - k + 1 : ℕ) : ℝ)) ^ k := by
  have hden_pos_nat : 0 < (N - k + 1) ^ k := by positivity
  have hdesc_pos_nat : 0 < N.descFactorial k :=
    lt_of_lt_of_le hden_pos_nat (theorem3_1B_descFactorial_lower hk)
  have hnum_le : ((∑ r ∈ Finset.range (k + 1), Nat.choose k r * m.descFactorial r : ℕ) : ℝ) ≤
      (m + 1 : ℝ) ^ k := by
    exact_mod_cast theorem3_1B_binomial_descFactorial_le k m
  have hden_le : (((N - k + 1 : ℕ) : ℝ)) ^ k ≤ (N.descFactorial k : ℝ) := by
    exact_mod_cast theorem3_1B_descFactorial_lower hk
  have hden_pos : (0 : ℝ) < (((N - k + 1 : ℕ) : ℝ)) ^ k := by positivity
  have hdesc_pos : (0 : ℝ) < (N.descFactorial k : ℝ) := by exact_mod_cast hdesc_pos_nat
  rw [div_pow]
  calc
    ((∑ r ∈ Finset.range (k + 1), Nat.choose k r * m.descFactorial r : ℕ) : ℝ) /
        (N.descFactorial k : ℝ)
        ≤ (m + 1 : ℝ) ^ k / (N.descFactorial k : ℝ) :=
          div_le_div_of_nonneg_right hnum_le hdesc_pos.le
    _ ≤ (m + 1 : ℝ) ^ k / (((N - k + 1 : ℕ) : ℝ)) ^ k :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden_le

/-- **Theorem III.1B Core (Strict Per-State Bound `< 2⁻ᵏ`).**
For `16 ≤ N`, `1 ≤ S`, `S + 2 ≤ N / 4`, with `k := S + 2` and `m := N / 4 - 1`,
the single-state success bound is strictly less than `2⁻ᵏ` (in fact `< 3⁻ᵏ`). -/
theorem theorem3_1B_single_state_lt_pow_two {N S : ℕ}
    (hN : 16 ≤ N) (hS1 : 1 ≤ S) (hS2 : S + 2 ≤ N / 4) :
    let k := S + 2
    let m := N / 4 - 1
    ((∑ r ∈ Finset.range (k + 1), Nat.choose k r * m.descFactorial r : ℕ) : ℝ) /
        (N.descFactorial k : ℝ) < ((2 : ℝ) ^ k)⁻¹ := by
  intro k m
  have hkN : k ≤ N := by omega
  have hle := theorem3_1B_hypergeom_cancellation_le (m := m) hkN
  have hratio_nat : 2 * (m + 1) < N - k + 1 := by omega
  have hratio : (m + 1 : ℝ) / ((N - k + 1 : ℕ) : ℝ) < 1 / 2 := by
    have hden_pos : (0 : ℝ) < ((N - k + 1 : ℕ) : ℝ) := by positivity
    rw [div_lt_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 : (2 : ℝ) * ((m : ℝ) + 1) = ((2 * (m + 1) : ℕ) : ℝ) := by push_cast; ring
    have h2 : ((2 * (m + 1) : ℕ) : ℝ) < ((N - k + 1 : ℕ) : ℝ) := by exact_mod_cast hratio_nat
    linarith
  have hk_ne : k ≠ 0 := by omega
  have hpow_lt : ((m + 1 : ℝ) / ((N - k + 1 : ℕ) : ℝ)) ^ k < (1 / 2 : ℝ) ^ k :=
    pow_lt_pow_left₀ hratio (by positivity) hk_ne
  rw [one_div, inv_pow] at hpow_lt
  exact lt_of_le_of_lt hle hpow_lt

/-- **Theorem III.1B Core (`2^S`-State Union Bound `< 1/4`).**
Under the same parameters, summing the single-state bound over all `2^S` starting states
yields `< 1 / 4`. -/
theorem theorem3_1B_union_bound_quarter {N S : ℕ}
    (hN : 16 ≤ N) (hS1 : 1 ≤ S) (hS2 : S + 2 ≤ N / 4) :
    let k := S + 2
    let m := N / 4 - 1
    (2 : ℝ) ^ S *
      (((∑ r ∈ Finset.range (k + 1), Nat.choose k r * m.descFactorial r : ℕ) : ℝ) /
        (N.descFactorial k : ℝ)) < 1 / 4 := by
  intro k m
  have hlt := theorem3_1B_single_state_lt_pow_two hN hS1 hS2
  have hmul : (2 : ℝ) ^ S *
      (((∑ r ∈ Finset.range (k + 1), Nat.choose k r * m.descFactorial r : ℕ) : ℝ) /
        (N.descFactorial k : ℝ)) < (2 : ℝ) ^ S * ((2 : ℝ) ^ k)⁻¹ :=
    mul_lt_mul_of_pos_left hlt (by positivity)
  have hsimp : (2 : ℝ) ^ S * ((2 : ℝ) ^ k)⁻¹ = 1 / 4 := by
    have hk_eq : k = S + 2 := rfl
    rw [hk_eq, pow_add]
    have h2S : (2 : ℝ) ^ S ≠ 0 := by positivity
    field_simp [h2S]
    norm_num
  linarith

/-- Finite union bound over `2^S` starting states: if each state's fast-success event has
probability `≤ 2^{-(S + 2)}`, then the union over all `2^S` states has probability `≤ 1 / 4`. -/
theorem theorem3_1B_finite_state_union_bound {Ω : Type*} [Fintype Ω]
    (μ : Ω → ℝ) (hμ_nonneg : ∀ ω, 0 ≤ μ ω) (S : ℕ)
    (E : Fin (2 ^ S) → Ω → Prop) [∀ σ, DecidablePred (E σ)]
    [DecidablePred (fun ω ↦ ∃ σ : Fin (2 ^ S), E σ ω)]
    (hstate : ∀ σ : Fin (2 ^ S),
      ∑ ω ∈ Finset.univ.filter (E σ), μ ω ≤ ((2 : ℝ) ^ (S + 2))⁻¹) :
    ∑ ω ∈ Finset.univ.filter (fun ω ↦ ∃ σ : Fin (2 ^ S), E σ ω), μ ω ≤ 1 / 4 := by
  classical
  have hsub : Finset.univ.filter (fun ω ↦ ∃ σ : Fin (2 ^ S), E σ ω) ⊆
      Finset.univ.biUnion (fun σ : Fin (2 ^ S) ↦ Finset.univ.filter (E σ)) := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
    rcases hω with ⟨σ, hσ⟩
    exact Finset.mem_biUnion.mpr ⟨σ, Finset.mem_univ σ, by simp [hσ]⟩
  have hbiUnion : ∀ s : Finset (Fin (2 ^ S)),
      ∑ ω ∈ s.biUnion (fun σ ↦ Finset.univ.filter (E σ)), μ ω ≤
        ∑ σ ∈ s, ∑ ω ∈ Finset.univ.filter (E σ), μ ω := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hui := Finset.sum_union_inter
        (s₁ := Finset.univ.filter (E a))
        (s₂ := s.biUnion (fun σ ↦ Finset.univ.filter (E σ)))
        (f := μ)
      have hinter_nonneg : 0 ≤ ∑ ω ∈ Finset.univ.filter (E a) ∩
          s.biUnion (fun σ ↦ Finset.univ.filter (E σ)), μ ω :=
        Finset.sum_nonneg fun ω _ ↦ hμ_nonneg ω
      linarith
  calc
    ∑ ω ∈ Finset.univ.filter (fun ω ↦ ∃ σ : Fin (2 ^ S), E σ ω), μ ω
        ≤ ∑ ω ∈ Finset.univ.biUnion (fun σ : Fin (2 ^ S) ↦ Finset.univ.filter (E σ)), μ ω :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ω _ _ ↦ hμ_nonneg ω)
    _ ≤ ∑ σ : Fin (2 ^ S), ∑ ω ∈ Finset.univ.filter (E σ), μ ω := hbiUnion Finset.univ
    _ ≤ ∑ _σ : Fin (2 ^ S), ((2 : ℝ) ^ (S + 2))⁻¹ :=
          Finset.sum_le_sum fun σ _ ↦ hstate σ
    _ = ((2 ^ S : ℕ) : ℝ) * ((2 : ℝ) ^ (S + 2))⁻¹ := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    _ = 1 / 4 := by
          push_cast
          rw [pow_add]
          have h2S : (2 : ℝ) ^ S ≠ 0 := by positivity
          field_simp [h2S]
          norm_num

/-- **Theorem III.1B Core (Adaptive Streaming Epoch-Counting Expectation Lower Bound).**
On any finite probability space `(Ω, μ)`, if the algorithm succeeds with probability `≥ 2/3`,
splits into `L = ⌊N / (S + 2)⌋` disjoint epochs each succeeding within `m = ⌊N / 4⌋ - 1` reads
with probability `≤ 1/4`, and `∑_t T_epoch t ≤ T_row`, then
`E[T_row] ≥ (5 / 12) * ⌊N / (S + 2)⌋ * (⌊N / 4⌋ - 1)`. -/
theorem theorem3_1B_epoch_counting_expectation {Ω : Type*} [Fintype Ω]
    (μ : Ω → ℝ) (hμ_nonneg : ∀ ω, 0 ≤ μ ω)
    (N S : ℕ)
    (succ : Ω → Prop) [DecidablePred succ]
    (T_epoch : Fin (N / (S + 2)) → Ω → ℕ) (T_row : Ω → ℕ)
    (hsucc : (2 / 3 : ℝ) ≤ ∑ ω ∈ Finset.univ.filter succ, μ ω)
    (hfast : ∀ t : Fin (N / (S + 2)),
      ∑ ω ∈ Finset.univ.filter (fun ω ↦ succ ω ∧ T_epoch t ω ≤ N / 4 - 1), μ ω ≤ 1 / 4)
    (hsum_le : ∀ ω : Ω, ∑ t : Fin (N / (S + 2)), T_epoch t ω ≤ T_row ω) :
    (5 / 12 : ℝ) * ((N / (S + 2) : ℕ) : ℝ) * ((N / 4 - 1 : ℕ) : ℝ) ≤
      ∑ ω : Ω, μ ω * (T_row ω : ℝ) := by
  classical
  let m : ℕ := N / 4 - 1
  have hepoch : ∀ t : Fin (N / (S + 2)),
      (5 / 12 : ℝ) * (m : ℝ) ≤ ∑ ω : Ω, μ ω * (T_epoch t ω : ℝ) := fun t ↦ by
    have hsplit_succ :
        ∑ ω ∈ Finset.univ.filter succ, μ ω =
          ∑ ω ∈ Finset.univ.filter (fun ω ↦ succ ω ∧ T_epoch t ω ≤ m), μ ω +
          ∑ ω ∈ Finset.univ.filter (fun ω ↦ succ ω ∧ ¬ (T_epoch t ω ≤ m)), μ ω := by
      have hdisj : Disjoint
          (Finset.univ.filter (fun ω ↦ succ ω ∧ T_epoch t ω ≤ m))
          (Finset.univ.filter (fun ω ↦ succ ω ∧ ¬ (T_epoch t ω ≤ m))) := by
        rw [Finset.disjoint_filter]
        intro ω _ h1 h2
        exact h2.2 h1.2
      rw [← Finset.sum_union hdisj]
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      tauto
    have hgt_prob : (5 / 12 : ℝ) ≤
        ∑ ω ∈ Finset.univ.filter (fun ω ↦ succ ω ∧ ¬ (T_epoch t ω ≤ m)), μ ω := by
      have hft := hfast t
      linarith
    calc
      (5 / 12 : ℝ) * (m : ℝ)
          ≤ (∑ ω ∈ Finset.univ.filter (fun ω ↦ succ ω ∧ ¬ (T_epoch t ω ≤ m)), μ ω) * (m : ℝ) :=
            mul_le_mul_of_nonneg_right hgt_prob (Nat.cast_nonneg m)
      _ = ∑ ω ∈ Finset.univ.filter (fun ω ↦ succ ω ∧ ¬ (T_epoch t ω ≤ m)), μ ω * (m : ℝ) :=
            Finset.sum_mul _ _ _
      _ ≤ ∑ ω ∈ Finset.univ.filter (fun ω ↦ succ ω ∧ ¬ (T_epoch t ω ≤ m)),
            μ ω * (T_epoch t ω : ℝ) := by
            refine Finset.sum_le_sum fun ω hω ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
            have hm_le : (m : ℝ) ≤ (T_epoch t ω : ℝ) := by
              exact_mod_cast (Nat.lt_of_not_ge hω.2).le
            exact mul_le_mul_of_nonneg_left hm_le (hμ_nonneg ω)
      _ ≤ ∑ ω : Ω, μ ω * (T_epoch t ω : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg fun ω ↦ mul_nonneg (hμ_nonneg ω) (Nat.cast_nonneg _)
  calc
    (5 / 12 : ℝ) * ((N / (S + 2) : ℕ) : ℝ) * (m : ℝ)
        = ∑ _t : Fin (N / (S + 2)), (5 / 12 : ℝ) * (m : ℝ) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          ring
    _ ≤ ∑ t : Fin (N / (S + 2)), ∑ ω : Ω, μ ω * (T_epoch t ω : ℝ) :=
          Finset.sum_le_sum fun t _ ↦ hepoch t
    _ = ∑ ω : Ω, ∑ t : Fin (N / (S + 2)), μ ω * (T_epoch t ω : ℝ) := Finset.sum_comm
    _ = ∑ ω : Ω, μ ω * (∑ t : Fin (N / (S + 2)), (T_epoch t ω : ℝ)) := by
          refine Finset.sum_congr rfl fun ω _ ↦ ?_
          rw [← Finset.mul_sum]
    _ ≤ ∑ ω : Ω, μ ω * (T_row ω : ℝ) := by
          refine Finset.sum_le_sum fun ω _ ↦ ?_
          have hle : ∑ t : Fin (N / (S + 2)), (T_epoch t ω : ℝ) ≤ (T_row ω : ℝ) := by
            exact_mod_cast hsum_le ω
          exact mul_le_mul_of_nonneg_left hle (hμ_nonneg ω)

/-! ## Section 3: Theorem III.6 Core — Unitary Walsh–Hadamard Shift & Sparse Addendum -/

/-- Exact integer Walsh–Hadamard matrix `H_n(x, y) = (-1)^⟨x, y⟩` indexed by `Fin n → Bool`. -/
def walshHadamardInt (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℤ :=
  Matrix.of fun x y ↦ ∏ i : Fin n, if x i && y i then (-1 : ℤ) else 1

/-- Real cast of the Walsh–Hadamard matrix `H_n`. -/
def walshHadamardReal (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℝ :=
  (walshHadamardInt n).map (Int.cast : ℤ → ℝ)

/-- Unitary (orthogonal) normalized Walsh–Hadamard matrix `U_n = 2^(-n/2) H_n`. -/
noncomputable def walshHadamardUnitary (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℝ :=
  ((Real.sqrt ((2 : ℝ) ^ n))⁻¹) • walshHadamardReal n

lemma walshHadamardInt_transpose (n : ℕ) : (walshHadamardInt n)ᵀ = walshHadamardInt n := by
  ext x y
  simp only [Matrix.transpose_apply, walshHadamardInt, Matrix.of_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Bool.and_comm]

lemma walshHadamardReal_transpose (n : ℕ) : (walshHadamardReal n)ᵀ = walshHadamardReal n := by
  ext x y
  have h := congrFun (congrFun (walshHadamardInt_transpose n) x) y
  simp only [Matrix.transpose_apply, walshHadamardReal, Matrix.map_apply]
  exact congrArg (Int.cast : ℤ → ℝ) h

/-- **Theorem III.6 Core (Exact Walsh–Hadamard Orthogonality over `ℤ`).**
For every `n : ℕ`, `H_n H_nᵀ = 2^n I`. -/
theorem theorem3_6_walshHadamard_orthogonality_int (n : ℕ) :
    walshHadamardInt n * (walshHadamardInt n)ᵀ =
      ((2 : ℤ) ^ n) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℤ) := by
  ext x z
  simp only [Matrix.mul_apply, Matrix.transpose_apply, walshHadamardInt, Matrix.of_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hprod_mul : ∀ y : Fin n → Bool,
      (∏ i : Fin n, if x i && y i then (-1 : ℤ) else 1) *
        (∏ i : Fin n, if z i && y i then (-1 : ℤ) else 1) =
      ∏ i : Fin n, (if x i && y i then (-1 : ℤ) else 1) *
        (if z i && y i then (-1 : ℤ) else 1) := fun y ↦ (Finset.prod_mul_distrib).symm
  simp_rw [hprod_mul]
  have hpi :
      ∑ y : Fin n → Bool,
        ∏ i : Fin n, (if x i && y i then (-1 : ℤ) else 1) *
          (if z i && y i then (-1 : ℤ) else 1) =
      ∏ i : Fin n, ∑ b : Bool,
        (if x i && b then (-1 : ℤ) else 1) * (if z i && b then (-1 : ℤ) else 1) := by
    have h := Finset.prod_univ_sum (t := fun _ : Fin n ↦ (Finset.univ : Finset Bool))
      (f := fun i b ↦ (if x i && b then (-1 : ℤ) else 1) *
        (if z i && b then (-1 : ℤ) else 1))
    rw [Fintype.piFinset_univ] at h
    exact h.symm
  rw [hpi]
  have hcoord : ∀ i : Fin n,
      ∑ b : Bool, (if x i && b then (-1 : ℤ) else 1) * (if z i && b then (-1 : ℤ) else 1) =
        if x i = z i then 2 else 0 := fun i ↦ by
    cases hx : x i <;> cases hz : z i <;> decide
  simp_rw [hcoord]
  by_cases hxz : x = z
  · subst hxz
    simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · simp only [hxz, ↓reduceIte, mul_zero]
    have hne : ∃ i : Fin n, x i ≠ z i := by
      by_contra hall
      push Not at hall
      exact hxz (funext hall)
    rcases hne with ⟨i₀, hi₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

/-- **Theorem III.6 Core (Exact Walsh–Hadamard Orthogonality over `ℝ`).** -/
theorem theorem3_6_walshHadamard_orthogonality_real (n : ℕ) :
    walshHadamardReal n * (walshHadamardReal n)ᵀ =
      ((2 : ℝ) ^ n) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℝ) := by
  have hint := theorem3_6_walshHadamard_orthogonality_int n
  ext x z
  have h := congrFun (congrFun hint x) z
  have hR : (((walshHadamardInt n * (walshHadamardInt n)ᵀ) x z : ℤ) : ℝ) =
      ((((2 : ℤ) ^ n • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℤ)) x z : ℤ) : ℝ) := by
    exact_mod_cast h
  simp only [Matrix.mul_apply, Matrix.transpose_apply, walshHadamardReal, Matrix.map_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hR ⊢
  push_cast at hR
  by_cases hxz : x = z <;> simpa [hxz] using hR

lemma walshHadamardReal_mul_self (n : ℕ) :
    walshHadamardReal n * walshHadamardReal n =
      ((2 : ℝ) ^ n) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℝ) := by
  have h := theorem3_6_walshHadamard_orthogonality_real n
  rwa [walshHadamardReal_transpose] at h

/-- The normalized Walsh–Hadamard matrix `U_n = 2^(-n/2) H_n` is orthogonal:
`U_nᵀ U_n = I` and `U_n U_nᵀ = I`. -/
theorem theorem3_6_walshHadamardUnitary_orth (n : ℕ) :
    (walshHadamardUnitary n)ᵀ * walshHadamardUnitary n = 1 ∧
      walshHadamardUnitary n * (walshHadamardUnitary n)ᵀ = 1 := by
  have hsq : ((Real.sqrt ((2 : ℝ) ^ n))⁻¹) * ((Real.sqrt ((2 : ℝ) ^ n))⁻¹) * (2 : ℝ) ^ n = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n),
      inv_mul_cancel₀ (by positivity)]
  have hright : walshHadamardUnitary n * (walshHadamardUnitary n)ᵀ = 1 := by
    unfold walshHadamardUnitary
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      theorem3_6_walshHadamard_orthogonality_real, smul_smul, hsq, one_smul]
  have hsym : (walshHadamardUnitary n)ᵀ = walshHadamardUnitary n := by
    unfold walshHadamardUnitary
    rw [Matrix.transpose_smul, walshHadamardReal_transpose]
  refine ⟨?_, hright⟩
  simpa [hsym] using hright

/-- **Theorem III.6 Core (Frobenius Norm Preservation under `2^(-n/2) H_n`).**
Left-multiplying any matrix `A` by `U_n = 2^(-n/2) H_n` preserves its squared Frobenius norm
identically. -/
theorem theorem3_6_walshHadamardUnitary_preserves_frobenius (n : ℕ)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℝ) :
    ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, ((walshHadamardUnitary n * A) x y) ^ 2 =
      ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, (A x y) ^ 2 := by
  have hfrob : ∀ M : Matrix (Fin n → Bool) (Fin n → Bool) ℝ,
      ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, (M x y) ^ 2 = (Mᵀ * M).trace := fun M ↦ by
    rw [Matrix.trace, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
  rw [hfrob (walshHadamardUnitary n * A), hfrob A, Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (walshHadamardUnitary n)ᵀ, (theorem3_6_walshHadamardUnitary_orth n).1,
    Matrix.one_mul]

/-- **Theorem III.6 Core (Scaled Walsh–Hadamard Lattice Shift & Rank/Error Transfer).**
Given `H_n = Z + G + E` with `Z = 2⁻ᵇ Z_int`, `G = 2^q G_int` (`n ≤ q`), and
`‖E‖_F² ≤ ε² (2ⁿ)²`, left-multiplying by `2⁻ⁿ H_n` produces `I = Z' + G' + E'` with:
1. `Z' = 2⁻⁽ᵇ⁺ⁿ⁾ (H_n Z_int)` and `G' = 2^(q - n) (H_n G_int)` over `ℤ`,
2. `rank(Z') = rank(Z)`,
3. `‖E'‖_F² = 2⁻ⁿ ‖E‖_F² ≤ ε² 2ⁿ = ε² ‖I‖_F²`,
4. `(b + n) + (q - n) = b + q`. -/
theorem theorem3_6_walshHadamard_scaled_transfer {n b q : ℕ} (hnq : n ≤ q) {ε : ℝ}
    (Z_int G_int : Matrix (Fin n → Bool) (Fin n → Bool) ℤ)
    (E : Matrix (Fin n → Bool) (Fin n → Bool) ℝ)
    (hdecomp : walshHadamardReal n =
      ((2 : ℝ) ^ b)⁻¹ • Z_int.map (Int.cast : ℤ → ℝ) +
      ((2 : ℝ) ^ q) • G_int.map (Int.cast : ℤ → ℝ) + E)
    (hE : ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, (E x y) ^ 2 ≤ ε ^ 2 * ((2 : ℝ) ^ n) ^ 2) :
    let Z : Matrix (Fin n → Bool) (Fin n → Bool) ℝ :=
      ((2 : ℝ) ^ b)⁻¹ • Z_int.map (Int.cast : ℤ → ℝ)
    let Z'_int : Matrix (Fin n → Bool) (Fin n → Bool) ℤ := walshHadamardInt n * Z_int
    let G'_int : Matrix (Fin n → Bool) (Fin n → Bool) ℤ := walshHadamardInt n * G_int
    let Z' : Matrix (Fin n → Bool) (Fin n → Bool) ℝ :=
      ((2 : ℝ) ^ (b + n))⁻¹ • Z'_int.map (Int.cast : ℤ → ℝ)
    let G' : Matrix (Fin n → Bool) (Fin n → Bool) ℝ :=
      ((2 : ℝ) ^ (q - n)) • G'_int.map (Int.cast : ℤ → ℝ)
    let E' : Matrix (Fin n → Bool) (Fin n → Bool) ℝ :=
      ((2 : ℝ) ^ n)⁻¹ • (walshHadamardReal n * E)
    (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℝ) = Z' + G' + E' ∧
    Z'.rank = Z.rank ∧
    ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, (E' x y) ^ 2 =
      ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, (E x y) ^ 2 ∧
    ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, (E' x y) ^ 2 ≤ ε ^ 2 * (2 : ℝ) ^ n ∧
    (b + n) + (q - n) = b + q := by
  intro Z Z'_int G'_int Z' G' E'
  have h2n_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hmap_mul : ∀ A : Matrix (Fin n → Bool) (Fin n → Bool) ℤ,
      (walshHadamardInt n * A).map (Int.cast : ℤ → ℝ) =
        walshHadamardReal n * A.map (Int.cast : ℤ → ℝ) := fun A ↦ by
    ext x y
    simp [walshHadamardReal, Matrix.mul_apply]
  have hZ'_eq : Z' = ((2 : ℝ) ^ n)⁻¹ • (walshHadamardReal n * Z) := by
    simp only [Z', Z'_int, Z, hmap_mul, Matrix.mul_smul, smul_smul, pow_add, mul_inv]
    congr 1
    ring
  have hG'_eq : G' = ((2 : ℝ) ^ n)⁻¹ • (walshHadamardReal n *
      (((2 : ℝ) ^ q) • G_int.map (Int.cast : ℤ → ℝ))) := by
    simp only [G', G'_int, hmap_mul, Matrix.mul_smul, smul_smul]
    congr 1
    have hq_split : (2 : ℝ) ^ q = (2 : ℝ) ^ n * (2 : ℝ) ^ (q - n) := by
      rw [← pow_add, Nat.add_sub_of_le hnq]
    rw [hq_split, ← mul_assoc, inv_mul_cancel₀ h2n_ne, one_mul]
  have hId : (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℝ) = Z' + G' + E' := by
    have hmul : ((2 : ℝ) ^ n)⁻¹ • (walshHadamardReal n * walshHadamardReal n) =
        (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℝ) := by
      rw [walshHadamardReal_mul_self, smul_smul, inv_mul_cancel₀ h2n_ne, one_smul]
    have hstep : ((2 : ℝ) ^ n)⁻¹ • (walshHadamardReal n * walshHadamardReal n) =
        ((2 : ℝ) ^ n)⁻¹ • (walshHadamardReal n *
          (Z + ((2 : ℝ) ^ q) • G_int.map (Int.cast : ℤ → ℝ) + E)) :=
      congrArg (fun M ↦ ((2 : ℝ) ^ n)⁻¹ • (walshHadamardReal n * M)) hdecomp
    rw [← hmul, hstep, Matrix.mul_add, Matrix.mul_add, smul_add, smul_add, ← hZ'_eq, ← hG'_eq]
  have hrank : Z'.rank = Z.rank := by
    have hZ'_mul : Z' = (((2 : ℝ) ^ n)⁻¹ • walshHadamardReal n) * Z := by
      rw [Matrix.smul_mul, ← hZ'_eq]
    have hinv : walshHadamardReal n * (((2 : ℝ) ^ n)⁻¹ • walshHadamardReal n) = 1 := by
      rw [Matrix.mul_smul, walshHadamardReal_mul_self, smul_smul, inv_mul_cancel₀ h2n_ne, one_smul]
    have hZ_mul : Z = walshHadamardReal n * Z' := by
      rw [hZ'_mul, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
    exact le_antisymm (by rw [hZ'_mul]; exact Matrix.rank_mul_le_right _ _)
      (by rw [hZ_mul]; exact Matrix.rank_mul_le_right _ _)
  have hE'_eq_unitary : E' = ((Real.sqrt ((2 : ℝ) ^ n))⁻¹) • (walshHadamardUnitary n * E) := by
    unfold walshHadamardUnitary
    rw [Matrix.smul_mul, smul_smul, ← mul_inv,
      Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)]
  have hE'_frob : ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, (E' x y) ^ 2 =
      ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, (E x y) ^ 2 := by
    rw [hE'_eq_unitary]
    have hterm : ∀ x y : Fin n → Bool,
        ((((Real.sqrt ((2 : ℝ) ^ n))⁻¹) • (walshHadamardUnitary n * E)) x y) ^ 2 =
          ((2 : ℝ) ^ n)⁻¹ * ((walshHadamardUnitary n * E) x y) ^ 2 := fun x y ↦ by
      simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, inv_pow,
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)]
    simp_rw [hterm, ← Finset.mul_sum]
    rw [theorem3_6_walshHadamardUnitary_preserves_frobenius]
  have hE'_le : ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, (E' x y) ^ 2 ≤ ε ^ 2 * (2 : ℝ) ^ n := by
    rw [hE'_frob]
    calc
      ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, (E x y) ^ 2
          ≤ ((2 : ℝ) ^ n)⁻¹ * (ε ^ 2 * ((2 : ℝ) ^ n) ^ 2) :=
            mul_le_mul_of_nonneg_left hE (by positivity)
      _ = ε ^ 2 * (2 : ℝ) ^ n := by
            field_simp [h2n_ne]
  exact ⟨hId, hrank, hE'_frob, hE'_le, by omega⟩

/-- **Theorem III.6A Sparse-Term Addendum (Exact Equivalence of Denominator Condition).**
For `k < N` and `0 ≤ ε'`, `ε' √(N / (N - k)) < 1 ↔ (ε')² N < N - k`. -/
theorem theorem3_6_sparse_addendum_cond_iff {N k : ℕ} (hk : k < N) {ε' : ℝ} (hε' : 0 ≤ ε') :
    ε' * Real.sqrt ((N : ℝ) / ((N - k : ℕ) : ℝ)) < 1 ↔
      ε' ^ 2 * (N : ℝ) < ((N - k : ℕ) : ℝ) := by
  have hNk_pos : (0 : ℝ) < ((N - k : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hk
  have hratio_nonneg : 0 ≤ (N : ℝ) / ((N - k : ℕ) : ℝ) := by positivity
  have hprod_nonneg : 0 ≤ ε' * Real.sqrt ((N : ℝ) / ((N - k : ℕ) : ℝ)) := by positivity
  constructor
  · intro hlt
    have hsq : (ε' * Real.sqrt ((N : ℝ) / ((N - k : ℕ) : ℝ))) ^ 2 < 1 ^ 2 :=
      pow_lt_pow_left₀ hlt hprod_nonneg (by norm_num)
    rw [mul_pow, Real.sq_sqrt hratio_nonneg, one_pow, mul_div_assoc', div_lt_one hNk_pos] at hsq
    exact hsq
  · intro hlt
    have hsq : (ε' * Real.sqrt ((N : ℝ) / ((N - k : ℕ) : ℝ))) ^ 2 < 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hratio_nonneg, one_pow, mul_div_assoc', div_lt_one hNk_pos]
      exact hlt
    nlinarith

/-- **Theorem III.6A Sparse-Term Addendum (Strict Positivity of the Adjusted Denominator).**
Whenever `k < N`, `0 ≤ ε'`, and `ε_eff := ε' √(N / (N - k)) < 1`, we have
`0 < 1 - ε_eff²`, `0 < √(1 - ε_eff²)`, and `(1 - ε_eff²)(N - k) = (1 - (ε')²) N - k`. -/
theorem theorem3_6_sparse_addendum_denom_pos {N k : ℕ} (hk : k < N) {ε' : ℝ} (hε' : 0 ≤ ε')
    (hcond : ε' * Real.sqrt ((N : ℝ) / ((N - k : ℕ) : ℝ)) < 1) :
    let ε_eff := ε' * Real.sqrt ((N : ℝ) / ((N - k : ℕ) : ℝ))
    0 < 1 - ε_eff ^ 2 ∧
    0 < Real.sqrt (1 - ε_eff ^ 2) ∧
    (1 - ε_eff ^ 2) * ((N - k : ℕ) : ℝ) = (1 - ε' ^ 2) * (N : ℝ) - (k : ℝ) := by
  intro ε_eff
  have hNk_pos : (0 : ℝ) < ((N - k : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hk
  have hratio_nonneg : 0 ≤ (N : ℝ) / ((N - k : ℕ) : ℝ) := by positivity
  have hε_eff_nonneg : 0 ≤ ε_eff := by positivity
  have h1 : 0 < 1 - ε_eff ^ 2 := by nlinarith
  have h2 : 0 < Real.sqrt (1 - ε_eff ^ 2) := Real.sqrt_pos.mpr h1
  have h3 : (1 - ε_eff ^ 2) * ((N - k : ℕ) : ℝ) = (1 - ε' ^ 2) * (N : ℝ) - (k : ℝ) := by
    have hsq : ε_eff ^ 2 = ε' ^ 2 * ((N : ℝ) / ((N - k : ℕ) : ℝ)) := by
      simp only [ε_eff, mul_pow, Real.sq_sqrt hratio_nonneg]
    have hsub : ((N - k : ℕ) : ℝ) = (N : ℝ) - (k : ℝ) := Nat.cast_sub hk.le
    rw [hsq, sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hNk_pos.ne', hsub]
    ring
  exact ⟨h1, h2, h3⟩

/-- **Theorem III.6A Sparse-Term Row-Deletion Submatrix Transfer.**
Deleting the at most `k < N` rows meeting `supp(S)` from `I_N = Z + G + E + S` yields a
principal `(N - k) × (N - k)` identity block with `S_sub = 0`, `rank(Z_sub) ≤ rank(Z)`, and
Frobenius error `‖E_sub‖_F² ≤ (ε' √(N / (N - k)))² (N - k)`. -/
theorem theorem3_6_sparse_row_deletion_frob {N k : ℕ} (hk : k < N) {ε' : ℝ}
    (Z G E S : Matrix (Fin N) (Fin N) ℝ)
    (hdecomp : (1 : Matrix (Fin N) (Fin N) ℝ) = Z + G + E + S)
    (hsupp : (Finset.univ.filter fun p : Fin N × Fin N ↦ S p.1 p.2 ≠ 0).card ≤ k)
    (hE : ∑ i : Fin N, ∑ j : Fin N, (E i j) ^ 2 ≤ ε' ^ 2 * (N : ℝ)) :
    ∃ ρ : Fin (N - k) → Fin N,
      Function.Injective ρ ∧
      S.submatrix ρ ρ = 0 ∧
      (1 : Matrix (Fin (N - k)) (Fin (N - k)) ℝ) =
        Z.submatrix ρ ρ + G.submatrix ρ ρ + E.submatrix ρ ρ ∧
      (Z.submatrix ρ ρ).rank ≤ Z.rank ∧
      ∑ i : Fin (N - k), ∑ j : Fin (N - k), (E.submatrix ρ ρ i j) ^ 2 ≤
        (ε' * Real.sqrt ((N : ℝ) / ((N - k : ℕ) : ℝ))) ^ 2 * ((N - k : ℕ) : ℝ) := by
  classical
  let badRows : Finset (Fin N) :=
    (Finset.univ.filter fun p : Fin N × Fin N ↦ S p.1 p.2 ≠ 0).image Prod.fst
  have hbad_card : badRows.card ≤ k :=
    (Finset.card_image_le).trans hsupp
  let goodRows : Finset (Fin N) := badRowsᶜ
  have hgood_card : N - k ≤ goodRows.card := by
    have hcompl : goodRows.card = N - badRows.card := by
      simp [goodRows, Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hgood_card
  let e : Fin (N - k) ≃ T := (Fintype.equivFinOfCardEq (by simp [hT_card])).symm
  let ρ : Fin (N - k) → Fin N := fun i ↦ (e i).1
  have hρ_inj : Function.Injective ρ :=
    Subtype.val_injective.comp e.injective
  have hρ_good : ∀ i : Fin (N - k), ρ i ∉ badRows := fun i ↦ by
    have hmem : ρ i ∈ goodRows := hT_sub (e i).2
    exact Finset.mem_compl.mp hmem
  have hS_sub : S.submatrix ρ ρ = 0 := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.zero_apply]
    by_contra hne
    have hmem : ρ i ∈ badRows := by
      refine Finset.mem_image.mpr ⟨(ρ i, ρ j), ?_, rfl⟩
      simp [hne]
    exact hρ_good i hmem
  have hId_sub : (1 : Matrix (Fin (N - k)) (Fin (N - k)) ℝ) =
      Z.submatrix ρ ρ + G.submatrix ρ ρ + E.submatrix ρ ρ := by
    ext i j
    have h1 : (1 : Matrix (Fin N) (Fin N) ℝ) (ρ i) (ρ j) =
        Z (ρ i) (ρ j) + G (ρ i) (ρ j) + E (ρ i) (ρ j) + S (ρ i) (ρ j) := by
      simpa using congrFun (congrFun hdecomp (ρ i)) (ρ j)
    have hS0 : S (ρ i) (ρ j) = 0 := by
      simpa [Matrix.submatrix_apply] using congrFun (congrFun hS_sub i) j
    have h1_ij : (1 : Matrix (Fin N) (Fin N) ℝ) (ρ i) (ρ j) =
        (1 : Matrix (Fin (N - k)) (Fin (N - k)) ℝ) i j := by
      by_cases hij : i = j
      · subst hij; simp
      · have hne : ρ i ≠ ρ j := fun h ↦ hij (hρ_inj h)
        simp [hij, hne]
    simp only [Matrix.add_apply, Matrix.submatrix_apply]
    linarith
  have hrank : (Z.submatrix ρ ρ).rank ≤ Z.rank := Matrix.rank_submatrix_le Z ρ ρ
  have hE_sub : ∑ i : Fin (N - k), ∑ j : Fin (N - k), (E.submatrix ρ ρ i j) ^ 2 ≤
      (ε' * Real.sqrt ((N : ℝ) / ((N - k : ℕ) : ℝ))) ^ 2 * ((N - k : ℕ) : ℝ) := by
    have hinj_pair : Function.Injective (fun p : Fin (N - k) × Fin (N - k) ↦ (ρ p.1, ρ p.2)) :=
      fun p₁ p₂ hp ↦ Prod.ext (hρ_inj (congrArg Prod.fst hp)) (hρ_inj (congrArg Prod.snd hp))
    have hle_full : ∑ i : Fin (N - k), ∑ j : Fin (N - k), (E.submatrix ρ ρ i j) ^ 2 ≤
        ∑ a : Fin N, ∑ b : Fin N, (E a b) ^ 2 := by
      have h1 : ∑ i : Fin (N - k), ∑ j : Fin (N - k), (E.submatrix ρ ρ i j) ^ 2 =
          ∑ p : Fin (N - k) × Fin (N - k), (E (ρ p.1) (ρ p.2)) ^ 2 := by
        rw [Fintype.sum_prod_type]; rfl
      have h2 : ∑ a : Fin N, ∑ b : Fin N, (E a b) ^ 2 =
          ∑ q : Fin N × Fin N, (E q.1 q.2) ^ 2 :=
        (Fintype.sum_prod_type (fun q : Fin N × Fin N ↦ (E q.1 q.2) ^ 2)).symm
      rw [h1, h2]
      calc
        ∑ p : Fin (N - k) × Fin (N - k), (E (ρ p.1) (ρ p.2)) ^ 2
            = ∑ q ∈ Finset.univ.image (fun p : Fin (N - k) × Fin (N - k) ↦ (ρ p.1, ρ p.2)),
                (E q.1 q.2) ^ 2 :=
              (Finset.sum_image (f := fun q : Fin N × Fin N ↦ (E q.1 q.2) ^ 2)
                (fun a _ b _ h ↦ hinj_pair h)).symm
        _ ≤ ∑ q : Fin N × Fin N, (E q.1 q.2) ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun q ↦ sq_nonneg (E q.1 q.2)
    have hNk_pos : (0 : ℝ) < ((N - k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hk
    have hratio_nonneg : 0 ≤ (N : ℝ) / ((N - k : ℕ) : ℝ) := by positivity
    have hrew : (ε' * Real.sqrt ((N : ℝ) / ((N - k : ℕ) : ℝ))) ^ 2 * ((N - k : ℕ) : ℝ) =
        ε' ^ 2 * (N : ℝ) := by
      rw [mul_pow, Real.sq_sqrt hratio_nonneg, mul_assoc, div_mul_cancel₀ _ hNk_pos.ne']
    rw [hrew]
    exact hle_full.trans hE
  exact ⟨ρ, hρ_inj, hS_sub, hId_sub, hrank, hE_sub⟩

end AttentionBounds.Part3
