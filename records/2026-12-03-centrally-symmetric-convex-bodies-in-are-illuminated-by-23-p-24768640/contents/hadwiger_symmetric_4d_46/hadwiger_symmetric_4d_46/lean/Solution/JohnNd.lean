import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Solution.Basic

open Set Metric Finset Filter
open scoped Topology

namespace Hadwiger4D
namespace JohnNd

noncomputable section

/-! ### General-`n` Euclidean `n × n` matrix helpers for John's ellipsoid theorem -/

/-- `n × n` real matrices equipped with the Frobenius Euclidean norm and inner product. -/
abbrev Mat (n : ℕ) := EuclideanSpace ℝ (Fin n × Fin n)

/-- Convert `M : Mat n` to `Matrix (Fin n) (Fin n) ℝ`. -/
def toMat {n : ℕ} (M : Mat n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ M (i, j)

/-- Convert `Matrix (Fin n) (Fin n) ℝ` to `Mat n`. -/
def ofMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Mat n :=
  WithLp.toLp 2 (fun p : Fin n × Fin n ↦ M p.1 p.2)

/-- Identity matrix in `Mat n`. -/
def matOne (n : ℕ) : Mat n := ofMat (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Matrix determinant on `Mat n`. -/
def matDet {n : ℕ} (M : Mat n) : ℝ := (toMat M).det

/-- Matrix trace on `Mat n`. -/
def matTrace {n : ℕ} (M : Mat n) : ℝ := (toMat M).trace

/-- Action of `M : Mat n` on `Rn n` as a continuous linear map. -/
def matApply {n : ℕ} (M : Mat n) : Rn n →L[ℝ] Rn n :=
  (Matrix.toEuclideanLin (toMat M)).toContinuousLinearMap

/-- Rank-1 matrix `v vᵀ` in `Mat n`. -/
def rankOne {n : ℕ} (v : Rn n) : Mat n :=
  WithLp.toLp 2 (fun p : Fin n × Fin n ↦ v p.1 * v p.2)

@[simp] lemma toMat_ofMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : toMat (ofMat M) = M := by
  ext i j; rfl

@[simp] lemma ofMat_toMat {n : ℕ} (M : Mat n) : ofMat (toMat M) = M := by
  ext ⟨i, j⟩; rfl

lemma toMat_add {n : ℕ} (M N : Mat n) : toMat (M + N) = toMat M + toMat N := by ext i j; rfl
lemma toMat_sub {n : ℕ} (M N : Mat n) : toMat (M - N) = toMat M - toMat N := by ext i j; rfl
lemma toMat_smul {n : ℕ} (c : ℝ) (M : Mat n) : toMat (c • M) = c • toMat M := by ext i j; rfl
lemma toMat_matOne (n : ℕ) : toMat (matOne n) = 1 := toMat_ofMat 1

lemma matApply_apply_coord {n : ℕ} (M : Mat n) (x : Rn n) (i : Fin n) :
    (matApply M x) i = ∑ j : Fin n, M (i, j) * x j := by
  simp [matApply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, toMat]

lemma matApply_matOne {n : ℕ} (x : Rn n) : matApply (matOne n) x = x := by
  ext i
  rw [matApply_apply_coord]
  simp [matOne, ofMat, Matrix.one_apply]

lemma matApply_add {n : ℕ} (M N : Mat n) (x : Rn n) :
    matApply (M + N) x = matApply M x + matApply N x := by
  ext i
  simp only [matApply_apply_coord, PiLp.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

lemma matApply_smul {n : ℕ} (c : ℝ) (M : Mat n) (x : Rn n) :
    matApply (c • M) x = c • matApply M x := by
  ext i
  simp only [matApply_apply_coord, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

lemma matApply_mul {n : ℕ} (M N : Mat n) (x : Rn n) :
    matApply (ofMat (toMat M * toMat N)) x = matApply M (matApply N x) := by
  ext i
  simp only [matApply_apply_coord, ofMat, toMat, Matrix.mul_apply, Matrix.of_apply]
  change ∑ j : Fin n, (∑ k : Fin n, M (i, k) * N (k, j)) * x j =
    ∑ k : Fin n, M (i, k) * ∑ j : Fin n, N (k, j) * x j
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

lemma matDet_matOne (n : ℕ) : matDet (matOne n) = 1 := by
  simp [matDet, toMat_matOne]

lemma matDet_smul {n : ℕ} (c : ℝ) (M : Mat n) : matDet (c • M) = c ^ n * matDet M := by
  simp [matDet, toMat_smul, Fintype.card_fin]

lemma matDet_mul {n : ℕ} (M N : Mat n) :
    matDet (ofMat (toMat M * toMat N)) = matDet M * matDet N := by
  simp [matDet, Matrix.det_mul]

lemma continuous_matDet {n : ℕ} : Continuous (matDet (n := n)) := by
  have heq : (matDet (n := n)) = fun M ↦
      ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, M (σ i, i) := by
    funext M
    rw [matDet, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
    rfl
  rw [heq]
  refine continuous_finsetSum _ fun σ _ ↦ continuous_const.mul ?_
  refine continuous_finsetProd _ fun i _ ↦ ?_
  exact (EuclideanSpace.proj (σ i, i) : Mat n →L[ℝ] ℝ).continuous

lemma continuous_matApply_fst {n : ℕ} (x : Rn n) : Continuous (fun M : Mat n ↦ matApply M x) := by
  have hpi : Continuous (fun M : Mat n ↦ fun i : Fin n ↦ ∑ j : Fin n, M (i, j) * x j) :=
    continuous_pi fun i ↦ continuous_finsetSum _ fun j _ ↦
      ((EuclideanSpace.proj (i, j) : Mat n →L[ℝ] ℝ).continuous).mul continuous_const
  have heq : (fun M : Mat n ↦ matApply M x) =
      (EuclideanSpace.equiv (Fin n) ℝ).symm ∘
        (fun M : Mat n ↦ fun i : Fin n ↦ ∑ j : Fin n, M (i, j) * x j) := by
    funext M; ext i; exact matApply_apply_coord M x i
  rw [heq]
  exact (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp hpi

lemma continuous_rankOne {n : ℕ} : Continuous (rankOne (n := n)) := by
  have hpi : Continuous (fun v : Rn n ↦ fun p : Fin n × Fin n ↦ v p.1 * v p.2) :=
    continuous_pi fun p ↦
      ((EuclideanSpace.proj p.1 : Rn n →L[ℝ] ℝ).continuous).mul
        ((EuclideanSpace.proj p.2 : Rn n →L[ℝ] ℝ).continuous)
  exact (EuclideanSpace.equiv (Fin n × Fin n) ℝ).symm.continuous.comp hpi

lemma inner_mat_eq {n : ℕ} (A B : Mat n) :
    inner ℝ A B = ∑ i : Fin n, ∑ j : Fin n, A (i, j) * B (i, j) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [mul_comm]

lemma inner_mat_matOne {n : ℕ} (A : Mat n) : inner ℝ A (matOne n) = matTrace A := by
  rw [inner_mat_eq]
  unfold matTrace Matrix.trace Matrix.diag
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [matOne, ofMat, toMat, Matrix.one_apply]

lemma inner_mat_rankOne {n : ℕ} (A : Mat n) (v : Rn n) :
    inner ℝ A (rankOne v) = inner ℝ v (matApply A v) := by
  rw [inner_mat_eq, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [matApply_apply_coord]
  change ∑ j : Fin n, A (i, j) * (v i * v j) = (∑ j : Fin n, A (i, j) * v j) * v i
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

lemma matTrace_matOne (n : ℕ) : matTrace (matOne n) = (n : ℝ) := by
  unfold matTrace Matrix.trace Matrix.diag
  simp [toMat_matOne]

lemma matTrace_sub {n : ℕ} (A B : Mat n) : matTrace (A - B) = matTrace A - matTrace B := by
  unfold matTrace; rw [toMat_sub, Matrix.trace_sub]

lemma matTrace_smul {n : ℕ} (c : ℝ) (A : Mat n) : matTrace (c • A) = c * matTrace A := by
  unfold matTrace; rw [toMat_smul, Matrix.trace_smul, smul_eq_mul]

/-- First-order expansion of `det (I + ε • A)` for all dimensions `n`. -/
lemma matDet_one_add_smul_bound {n : ℕ} (A : Mat n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, |ε| ≤ 1 →
      |matDet (matOne n + ε • A) - (1 + ε * matTrace A)| ≤ C * ε ^ 2 := by
  -- Step 1: Diagonal product bound `|∏ i ∈ s, (1 + ε a i) - (1 + ε ∑ i ∈ s, a i)| ≤ C_s ε^2`.
  have hdiag : ∀ s : Finset (Fin n), ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, |ε| ≤ 1 →
      |∏ i ∈ s, (1 + ε * A (i, i)) - (1 + ε * ∑ i ∈ s, A (i, i))| ≤ C * ε ^ 2 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨0, le_refl 0, fun ε _ ↦ by simp⟩
    | @insert x s hx ih =>
      obtain ⟨Cs, hCs, hbd⟩ := ih
      let M : ℝ := (1 + |A (x, x)|) * Cs + |A (x, x)| * |∑ i ∈ s, A (i, i)|
      refine ⟨M, by positivity, fun ε hε ↦ ?_⟩
      rw [Finset.prod_insert hx, Finset.sum_insert hx]
      have hdecomp : (1 + ε * A (x, x)) * ∏ i ∈ s, (1 + ε * A (i, i)) -
          (1 + ε * (A (x, x) + ∑ i ∈ s, A (i, i))) =
          (1 + ε * A (x, x)) * (∏ i ∈ s, (1 + ε * A (i, i)) - (1 + ε * ∑ i ∈ s, A (i, i))) +
          ε ^ 2 * (A (x, x) * ∑ i ∈ s, A (i, i)) := by ring
      rw [hdecomp]
      have h1 : |1 + ε * A (x, x)| ≤ 1 + |A (x, x)| := by
        calc |1 + ε * A (x, x)| ≤ |1| + |ε * A (x, x)| := abs_add_le _ _
          _ = 1 + |ε| * |A (x, x)| := by rw [abs_one, abs_mul]
          _ ≤ 1 + 1 * |A (x, x)| := by gcongr
          _ = 1 + |A (x, x)| := by ring
      have h2 := hbd ε hε
      calc |(1 + ε * A (x, x)) * (∏ i ∈ s, (1 + ε * A (i, i)) - (1 + ε * ∑ i ∈ s, A (i, i))) +
            ε ^ 2 * (A (x, x) * ∑ i ∈ s, A (i, i))|
          ≤ |(1 + ε * A (x, x)) * (∏ i ∈ s, (1 + ε * A (i, i)) - (1 + ε * ∑ i ∈ s, A (i, i)))| +
            |ε ^ 2 * (A (x, x) * ∑ i ∈ s, A (i, i))| := abs_add_le _ _
        _ = |1 + ε * A (x, x)| * |∏ i ∈ s, (1 + ε * A (i, i)) - (1 + ε * ∑ i ∈ s, A (i, i))| +
            ε ^ 2 * (|A (x, x)| * |∑ i ∈ s, A (i, i)|) := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ε)]
        _ ≤ (1 + |A (x, x)|) * (Cs * ε ^ 2) + ε ^ 2 * (|A (x, x)| * |∑ i ∈ s, A (i, i)|) := by
              gcongr
        _ = M * ε ^ 2 := by dsimp only [M]; ring
  obtain ⟨C0, hC0, hdiag_univ⟩ := hdiag Finset.univ
  -- Step 2: Each non-identity permutation σ ≠ 1 moves at least two indices, giving O(ε^2).
  have hoff : ∀ σ : Equiv.Perm (Fin n), σ ≠ 1 → ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, |ε| ≤ 1 →
      |∏ i : Fin n, ((if σ i = i then (1 : ℝ) else 0) + ε * A (σ i, i))| ≤ C * ε ^ 2 := by
    intro σ hσ
    have hex : ∃ i₁ : Fin n, σ i₁ ≠ i₁ := by
      by_contra hall
      push Not at hall
      exact hσ (Equiv.ext hall)
    obtain ⟨i₁, hi₁⟩ := hex
    let i₂ : Fin n := σ i₁
    have hne : i₂ ≠ i₁ := hi₁
    have hi₂ : σ i₂ ≠ i₂ := fun h ↦ hi₁ (σ.injective h)
    let f : Fin n → ℝ → ℝ := fun i ε ↦ (if σ i = i then (1 : ℝ) else 0) + ε * A (σ i, i)
    let rest : Finset (Fin n) := (Finset.univ.erase i₁).erase i₂
    let C : ℝ := |A (σ i₁, i₁)| * |A (σ i₂, i₂)| * ∏ i ∈ rest, (1 + |A (σ i, i)|)
    refine ⟨C, by positivity, fun ε hε ↦ ?_⟩
    have hi₁_mem : i₁ ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i₁
    have hi₂_mem : i₂ ∈ (Finset.univ : Finset (Fin n)).erase i₁ :=
      Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i₂⟩
    have hprod_eq : ∏ i : Fin n, f i ε = f i₁ ε * (f i₂ ε * ∏ i ∈ rest, f i ε) := by
      rw [← Finset.mul_prod_erase _ _ hi₁_mem, ← Finset.mul_prod_erase _ _ hi₂_mem]
    change |∏ i : Fin n, f i ε| ≤ C * ε ^ 2
    rw [hprod_eq, abs_mul, abs_mul, Finset.abs_prod]
    have hf1 : |f i₁ ε| = |ε| * |A (σ i₁, i₁)| := by
      simp [f, hi₁, abs_mul]
    have hf2 : |f i₂ ε| = |ε| * |A (σ i₂, i₂)| := by
      simp [f, hi₂, abs_mul]
    have hrest : ∏ i ∈ rest, |f i ε| ≤ ∏ i ∈ rest, (1 + |A (σ i, i)|) := by
      refine Finset.prod_le_prod (fun i _ ↦ abs_nonneg _) fun i _ ↦ ?_
      dsimp only [f]
      split_ifs
      · calc |1 + ε * A (σ i, i)| ≤ |1| + |ε * A (σ i, i)| := abs_add_le _ _
          _ = 1 + |ε| * |A (σ i, i)| := by rw [abs_one, abs_mul]
          _ ≤ 1 + 1 * |A (σ i, i)| := by gcongr
          _ = 1 + |A (σ i, i)| := by ring
      · rw [zero_add, abs_mul]
        calc |ε| * |A (σ i, i)| ≤ 1 * |A (σ i, i)| := by gcongr
          _ ≤ 1 + |A (σ i, i)| := by linarith
    rw [hf1, hf2]
    have hsq : |ε| * |ε| = ε ^ 2 := by rw [← sq, sq_abs]
    calc |ε| * |A (σ i₁, i₁)| * (|ε| * |A (σ i₂, i₂)| * ∏ i ∈ rest, |f i ε|)
        = (|A (σ i₁, i₁)| * |A (σ i₂, i₂)| * ∏ i ∈ rest, |f i ε|) * (|ε| * |ε|) := by ring
      _ ≤ (|A (σ i₁, i₁)| * |A (σ i₂, i₂)| * ∏ i ∈ rest, (1 + |A (σ i, i)|)) * (|ε| * |ε|) := by
            gcongr
      _ = C * ε ^ 2 := by rw [hsq]
  choose Coff hCoff_nonneg hCoff_bd using fun σ : {σ : Equiv.Perm (Fin n) // σ ≠ 1} ↦ hoff σ.1 σ.2
  let C_tot : ℝ := C0 + ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).erase 1,
    if h : σ ≠ 1 then Coff ⟨σ, h⟩ else 0
  have hCtot_nonneg : 0 ≤ C_tot := by
    refine add_nonneg hC0 (Finset.sum_nonneg fun σ _ ↦ ?_)
    split_ifs with h
    · exact hCoff_nonneg ⟨σ, h⟩
    · exact le_refl 0
  refine ⟨C_tot, hCtot_nonneg, fun ε hε ↦ ?_⟩
  have hdet_eq : matDet (matOne n + ε • A) =
      (∏ i : Fin n, (1 + ε * A (i, i))) +
      ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).erase 1,
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ i : Fin n, ((if σ i = i then (1 : ℝ) else 0) + ε * A (σ i, i)) := by
    rw [matDet, Matrix.det_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin n)))]
    congr 1
    · simp only [Equiv.Perm.sign_one, one_smul]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [toMat, matOne, ofMat, Matrix.one_apply]
    · refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Units.smul_def, zsmul_eq_mul]
      rfl
  have htr_eq : matTrace A = ∑ i : Fin n, A (i, i) := rfl
  rw [hdet_eq, htr_eq]
  have hrearr :
      (∏ i : Fin n, (1 + ε * A (i, i))) +
        (∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).erase 1,
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∏ i : Fin n, ((if σ i = i then (1 : ℝ) else 0) + ε * A (σ i, i))) -
        (1 + ε * ∑ i : Fin n, A (i, i)) =
      (∏ i : Fin n, (1 + ε * A (i, i)) - (1 + ε * ∑ i : Fin n, A (i, i))) +
        ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).erase 1,
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∏ i : Fin n, ((if σ i = i then (1 : ℝ) else 0) + ε * A (σ i, i)) := by ring
  rw [hrearr]
  calc |(∏ i : Fin n, (1 + ε * A (i, i)) - (1 + ε * ∑ i : Fin n, A (i, i))) +
        ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).erase 1,
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∏ i : Fin n, ((if σ i = i then (1 : ℝ) else 0) + ε * A (σ i, i))|
      ≤ |∏ i : Fin n, (1 + ε * A (i, i)) - (1 + ε * ∑ i : Fin n, A (i, i))| +
        |∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).erase 1,
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∏ i : Fin n, ((if σ i = i then (1 : ℝ) else 0) + ε * A (σ i, i))| := abs_add_le _ _
    _ ≤ C0 * ε ^ 2 + ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).erase 1,
          |((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∏ i : Fin n, ((if σ i = i then (1 : ℝ) else 0) + ε * A (σ i, i))| := by
          gcongr
          · exact hdiag_univ ε hε
          · exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ C0 * ε ^ 2 + ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).erase 1,
          (if h : σ ≠ 1 then Coff ⟨σ, h⟩ else 0) * ε ^ 2 := by
          gcongr with σ hσ
          have hne : σ ≠ 1 := (Finset.mem_erase.mp hσ).1
          rw [dif_pos hne, abs_mul]
          have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
          rw [hsign, one_mul]
          exact hCoff_bd ⟨σ, hne⟩ ε hε
    _ = C_tot * ε ^ 2 := by
          dsimp only [C_tot]; rw [← Finset.sum_mul, add_mul]

/-- Invertible `Mat n` yields a continuous linear equivalence `Rn n ≃L[ℝ] Rn n`. -/
def matEquiv {n : ℕ} (M : Mat n) (hdet : matDet M ≠ 0) : Rn n ≃L[ℝ] Rn n :=
  let hunit : IsUnit (toMat M).det := isUnit_iff_ne_zero.mpr hdet
  let e : Rn n ≃ₗ[ℝ] Rn n :=
    { toFun := matApply M
      map_add' := map_add (matApply M)
      map_smul' := map_smul (matApply M)
      invFun := matApply (ofMat (toMat M)⁻¹)
      left_inv := fun x ↦ by
        rw [← matApply_mul, toMat_ofMat, Matrix.nonsing_inv_mul _ hunit, ← matOne, matApply_matOne]
      right_inv := fun x ↦ by
        rw [← matApply_mul, toMat_ofMat, Matrix.mul_nonsing_inv _ hunit, ← matOne, matApply_matOne] }
  e.toContinuousLinearEquiv

/-- Carathéodory compactness: the convex hull of a compact subset of `Mat n` is compact. -/
lemma isCompact_convexHull_mat {n : ℕ} {s : Set (Mat n)} (hs : IsCompact s) :
    IsCompact (convexHull ℝ s) := by
  by_cases hne : s.Nonempty
  · rcases hne with ⟨x₀, hx₀⟩
    let d := Module.finrank ℝ (Mat n)
    let K : Set ((Fin (d + 1) → ℝ) × (Fin (d + 1) → Mat n)) :=
      stdSimplex ℝ (Fin (d + 1)) ×ˢ Set.pi Set.univ (fun _ ↦ s)
    let Φ : (Fin (d + 1) → ℝ) × (Fin (d + 1) → Mat n) → Mat n :=
      fun p ↦ ∑ i : Fin (d + 1), p.1 i • p.2 i
    have hK_comp : IsCompact K :=
      IsCompact.prod (isCompact_stdSimplex ℝ (Fin (d + 1)))
        (isCompact_univ_pi fun _ ↦ hs)
    have hΦ_cont : Continuous Φ :=
      continuous_finsetSum _ fun i _ ↦
        ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)
    have hEq : convexHull ℝ s = Φ '' K := by
      apply Set.Subset.antisymm
      · intro x hx
        obtain ⟨ι, hfin, z, w, hz, hind, hwpos, hwsum, hcomb⟩ :=
          eq_pos_convex_span_of_mem_convexHull hx
        have hcard : Fintype.card ι ≤ d + 1 :=
          (AffineIndependent.card_le_finrank_succ hind).trans
            (Nat.add_le_add_right (Submodule.finrank_le _) 1)
        let e := Fintype.equivFin ι
        let w' : Fin (d + 1) → ℝ := fun k ↦
          if hk : k.1 < Fintype.card ι then w (e.symm ⟨k.1, hk⟩) else 0
        let z' : Fin (d + 1) → Mat n := fun k ↦
          if hk : k.1 < Fintype.card ι then z (e.symm ⟨k.1, hk⟩) else x₀
        refine ⟨(w', z'), ⟨?_, ?_⟩, ?_⟩
        · refine ⟨fun k ↦ ?_, ?_⟩
          · dsimp only [w']; split_ifs with hk
            · exact le_of_lt (hwpos _)
            · exact le_refl 0
          · have hsum_eq : ∑ k : Fin (d + 1), w' k =
                ∑ j : Fin (Fintype.card ι), w (e.symm j) := by
              rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
                (p := fun k : Fin (d + 1) ↦ k.1 < Fintype.card ι)]
              have hzero : ∑ k ∈ Finset.univ.filter
                  (fun k : Fin (d + 1) ↦ ¬ k.1 < Fintype.card ι), w' k = 0 := by
                refine Finset.sum_eq_zero fun k hk ↦ ?_
                have hnk : ¬ k.1 < Fintype.card ι := (Finset.mem_filter.mp hk).2
                simp [w', hnk]
              rw [hzero, add_zero]
              refine Finset.sum_bij
                (fun k hk ↦ (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin (Fintype.card ι)))
                (fun _ _ ↦ Finset.mem_univ _)
                (fun k₁ _ k₂ _ h ↦ Fin.ext (congr_arg (Fin.val : Fin (Fintype.card ι) → ℕ) h))
                (fun j _ ↦ ⟨⟨j.1, lt_of_lt_of_le j.2 hcard⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
                (fun k hk ↦ by
                  have hk' : k.1 < Fintype.card ι := (Finset.mem_filter.mp hk).2
                  simp [w', hk'])
            rw [hsum_eq, Equiv.sum_comp e.symm w, hwsum]
        · intro k _
          dsimp only [z']; split_ifs with hk
          · exact hz (Set.mem_range_self _)
          · exact hx₀
        · dsimp only [Φ]
          have hsum_eq : ∑ k : Fin (d + 1), w' k • z' k =
              ∑ j : Fin (Fintype.card ι), w (e.symm j) • z (e.symm j) := by
            rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
              (p := fun k : Fin (d + 1) ↦ k.1 < Fintype.card ι)]
            have hzero : ∑ k ∈ Finset.univ.filter
                (fun k : Fin (d + 1) ↦ ¬ k.1 < Fintype.card ι), w' k • z' k = 0 := by
              refine Finset.sum_eq_zero fun k hk ↦ ?_
              have hnk : ¬ k.1 < Fintype.card ι := (Finset.mem_filter.mp hk).2
              simp [w', hnk]
            rw [hzero, add_zero]
            refine Finset.sum_bij
              (fun k hk ↦ (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin (Fintype.card ι)))
              (fun _ _ ↦ Finset.mem_univ _)
              (fun k₁ _ k₂ _ h ↦ Fin.ext (congr_arg (Fin.val : Fin (Fintype.card ι) → ℕ) h))
              (fun j _ ↦ ⟨⟨j.1, lt_of_lt_of_le j.2 hcard⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
              (fun k hk ↦ by
                have hk' : k.1 < Fintype.card ι := (Finset.mem_filter.mp hk).2
                simp [w', z', hk'])
          rw [hsum_eq, Equiv.sum_comp e.symm (fun i ↦ w i • z i), hcomb]
      · rintro _ ⟨⟨w, z⟩, ⟨hw, hz⟩, rfl⟩
        exact (convex_convexHull ℝ s).sum_mem (fun i _ ↦ hw.1 i) hw.2
          (fun i _ ↦ subset_convexHull ℝ s (hz i (mem_univ i)))
    rw [hEq]
    exact hK_comp.image hΦ_cont
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, convexHull_empty]
    exact isCompact_empty

/-! ### John's theorem for centrally symmetric convex bodies in `ℝⁿ` (`n ≥ 1`) -/

private lemma contact_abs_inner_le_one {n : ℕ} {S' : Set (Rn n)}
    (hS' : IsConvexBody S')
    (hS'_symm : ∀ x : Rn n, x ∈ S' ↔ -x ∈ S')
    (hS'_zero : (0 : Rn n) ∈ interior S')
    (hB : Metric.closedBall (0 : Rn n) 1 ⊆ S')
    {v : Rn n} (hv_norm : ‖v‖ = 1) (hv_fr : v ∈ frontier S') :
    ∀ x ∈ S', |inner ℝ v x| ≤ 1 := by
  have hv_not_int : v ∉ interior S' := hv_fr.2
  obtain ⟨f, hf⟩ :=
    geometric_hahn_banach_open_point hS'.2.1.interior isOpen_interior hv_not_int
  let w : Rn n := (InnerProductSpace.toDual ℝ (Rn n)).symm f
  have hfw : ∀ y : Rn n, f y = inner ℝ w y := fun y ↦ by
    have h1 := InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (E := Rn n) (x := w) (y := y)
    have h2 : InnerProductSpace.toDual ℝ (Rn n) w = f :=
      (InnerProductSpace.toDual ℝ (Rn n)).apply_symm_apply f
    rw [h2] at h1; exact h1
  have hf0 : 0 < inner ℝ w v := by
    have h := hf 0 hS'_zero
    rw [hfw 0, hfw v, inner_zero_right] at h; exact h
  have hw_ne : w ≠ 0 := by
    intro h0; rw [h0, inner_zero_left] at hf0; exact lt_irrefl 0 hf0
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  let u : Rn n := ‖w‖⁻¹ • w
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos), inv_mul_cancel₀ hw_pos.ne']
  have hu_int : ∀ y ∈ interior S', inner ℝ u y < inner ℝ u v := by
    intro y hy
    have h := hf y hy
    rw [hfw y, hfw v] at h
    simp only [u, inner_smul_left, RCLike.conj_to_real]
    exact mul_lt_mul_of_pos_left h (inv_pos.mpr hw_pos)
  have hu_le : ∀ x ∈ S', inner ℝ u x ≤ inner ℝ u v := by
    intro x hx
    have ht : ∀ k : ℕ, inner ℝ u (((1 : ℝ) - 1 / ((k : ℝ) + 2)) • x) < inner ℝ u v := by
      intro k
      have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      have hk_le : 1 / ((k : ℝ) + 2) ≤ 1 := by
        rw [div_le_one (by positivity : (0 : ℝ) < (k : ℝ) + 2)]; linarith
      have hmem : (1 / ((k : ℝ) + 2)) • (0 : Rn n) +
          (1 - 1 / ((k : ℝ) + 2)) • x ∈ interior S' :=
        hS'.2.1.combo_interior_self_mem_interior hS'_zero hx hk_pos (by linarith) (by ring)
      rw [smul_zero, zero_add] at hmem
      exact hu_int _ hmem
    have htend : Tendsto (fun k : ℕ ↦ inner ℝ u (((1 : ℝ) - 1 / ((k : ℝ) + 2)) • x))
        atTop (𝓝 (inner ℝ u x)) := by
      have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) - 1 / ((k : ℝ) + 2)) atTop (𝓝 1) := by
        have h0_raw : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        have h0_eq : (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) =
            fun k : ℕ ↦ (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) := by
          funext k; push_cast; ring
        have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
          rw [h0_eq]; exact h0_raw
        simpa using tendsto_const_nhds.sub h0
      have h2 : Tendsto (fun k : ℕ ↦ ((1 : ℝ) - 1 / ((k : ℝ) + 2)) • x) atTop (𝓝 ((1 : ℝ) • x)) :=
        h1.smul_const x
      rw [one_smul] at h2
      exact (continuous_const.inner (𝕜 := ℝ) continuous_id).continuousAt.tendsto.comp h2
    exact le_of_tendsto htend (Eventually.of_forall fun k ↦ le_of_lt (ht k))
  have hu_mem : u ∈ S' := hB (by rw [Metric.mem_closedBall, dist_zero_right, hu_norm])
  have h1 : (1 : ℝ) ≤ inner ℝ u v := by
    have h := hu_le u hu_mem
    rwa [real_inner_self_eq_norm_sq, hu_norm, one_pow] at h
  have h2 : inner ℝ u v ≤ 1 := by
    calc inner ℝ u v ≤ |inner ℝ u v| := le_abs_self _
      _ ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
      _ = 1 := by rw [hu_norm, hv_norm, mul_one]
  have huv_eq : inner ℝ u v = 1 := le_antisymm h2 h1
  have huv : u = v := by
    have hsq : ‖u - v‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hu_norm, hv_norm, huv_eq]; ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  rw [huv] at hu_le
  intro x hx
  have hpos : inner ℝ v x ≤ 1 := by
    have h := hu_le x hx
    rwa [real_inner_self_eq_norm_sq, hv_norm, one_pow] at h
  have hneg : -inner ℝ v x ≤ 1 := by
    have h := hu_le (-x) ((hS'_symm x).mp hx)
    rwa [inner_neg_right, real_inner_self_eq_norm_sq, hv_norm, one_pow] at h
  exact abs_le.mpr ⟨by linarith, hpos⟩

private lemma one_div_n_matOne_mem_convexHull_contact {n : ℕ} (hn : 1 ≤ n) {S' : Set (Rn n)}
    (hS' : IsConvexBody S')
    (hS'_zero : (0 : Rn n) ∈ interior S')
    (hB : Metric.closedBall (0 : Rn n) 1 ⊆ S')
    (hmax : ∀ T : Mat n, matApply T '' Metric.closedBall (0 : Rn n) 1 ⊆ S' → |matDet T| ≤ 1) :
    (1 / (n : ℝ)) • matOne n ∈
      convexHull ℝ (rankOne '' (Metric.sphere (0 : Rn n) 1 ∩ frontier S')) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let C : Set (Rn n) := Metric.sphere (0 : Rn n) 1 ∩ frontier S'
  have hC_comp : IsCompact C :=
    (isCompact_sphere (0 : Rn n) 1).inter_right isClosed_frontier
  let Q : Set (Mat n) := convexHull ℝ (rankOne '' C)
  have hQ_comp : IsCompact Q :=
    isCompact_convexHull_mat (hC_comp.image continuous_rankOne)
  by_contra hnotmem
  obtain ⟨f, u, hfu, huI⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hQ_comp.isClosed hnotmem
  let A : Mat n := (InnerProductSpace.toDual ℝ (Mat n)).symm f
  have hfA : ∀ X : Mat n, f X = inner ℝ A X := fun X ↦ by
    have h1 := InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (E := Mat n) (x := A) (y := X)
    have h2 : InnerProductSpace.toDual ℝ (Mat n) A = f :=
      (InnerProductSpace.toDual ℝ (Mat n)).apply_symm_apply f
    rw [h2] at h1; exact h1
  let δ : ℝ := f ((1 / (n : ℝ)) • matOne n) - u
  have hδ : 0 < δ := sub_pos.mpr huI
  have hfI : f ((1 / (n : ℝ)) • matOne n) = (1 / (n : ℝ)) * matTrace A := by
    rw [hfA, inner_smul_right, inner_mat_matOne]
  let A₀ : Mat n := A - ((1 / (n : ℝ)) * matTrace A - δ / 2) • matOne n
  have htrA₀ : matTrace A₀ = (n : ℝ) * (δ / 2) := by
    dsimp only [A₀]
    rw [matTrace_sub, matTrace_smul, matTrace_matOne]
    field_simp [hn_pos.ne']; ring
  have hneg_C : ∀ v ∈ C, inner ℝ v (matApply A₀ v) < -δ / 2 := by
    intro v hv
    have hv_norm : ‖v‖ = 1 := by
      have := hv.1; rwa [Metric.mem_sphere, dist_zero_right] at this
    have hvQ : rankOne v ∈ Q := subset_convexHull ℝ _ ⟨v, hv, rfl⟩
    have hfv : inner ℝ A (rankOne v) < u := by rw [← hfA]; exact hfu _ hvQ
    have h1 : inner ℝ (matOne n) (rankOne v) = 1 := by
      rw [inner_mat_rankOne, matApply_matOne, real_inner_self_eq_norm_sq, hv_norm, one_pow]
    rw [← inner_mat_rankOne]
    dsimp only [A₀]
    rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, h1, mul_one]
    have hu_eq : u = (1 / (n : ℝ)) * matTrace A - δ := by linarith [hfI]
    linarith
  -- Perturbation claim: `(I + ε A₀)(Bⁿ) ⊆ S'` for all sufficiently small `ε > 0`.
  have hperturb : ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      matApply (matOne n + ε • A₀) '' Metric.closedBall (0 : Rn n) 1 ⊆ S' := by
    by_contra hfail
    push Not at hfail
    have hex : ∀ k : ℕ, ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / ((k : ℝ) + 1) ∧
        ∃ u : Rn n, u ∈ Metric.sphere (0 : Rn n) 1 ∧ matApply (matOne n + ε • A₀) u ∉ S' := by
      intro k
      obtain ⟨ε, hεpos, hεle, hnsub⟩ := hfail (1 / ((k : ℝ) + 1)) (by positivity)
      rw [Set.not_subset] at hnsub
      rcases hnsub with ⟨_, ⟨x, hx, rfl⟩, hx_nmem⟩
      have hx_ne : x ≠ 0 := by
        intro h0; rw [h0, map_zero] at hx_nmem; exact hx_nmem (interior_subset hS'_zero)
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
      have hx_le : ‖x‖ ≤ 1 := by rwa [Metric.mem_closedBall, dist_zero_right] at hx
      let w : Rn n := ‖x‖⁻¹ • x
      have hw_sph : w ∈ Metric.sphere (0 : Rn n) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hx_pos), inv_mul_cancel₀ hx_pos.ne']
      have hw_nmem : matApply (matOne n + ε • A₀) w ∉ S' := by
        intro hw_mem
        have hcombo : (1 - ‖x‖) • (0 : Rn n) + ‖x‖ • matApply (matOne n + ε • A₀) w ∈ S' :=
          hS'.2.1 (interior_subset hS'_zero) hw_mem (by linarith) (le_of_lt hx_pos) (by ring)
        rw [smul_zero, zero_add, ← map_smul] at hcombo
        have hxw : ‖x‖ • w = x := by simp [w, smul_smul, mul_inv_cancel₀ hx_pos.ne']
        rw [hxw] at hcombo
        exact hx_nmem hcombo
      exact ⟨ε, hεpos, hεle, w, hw_sph, hw_nmem⟩
    choose ε hεpos hεle u hu_sph hu_nmem using hex
    obtain ⟨u_star, hu_star_sph, φ, hφ_mono, hu_tend⟩ :=
      (isCompact_sphere (0 : Rn n) 1).tendsto_subseq hu_sph
    have hε_tend : Tendsto (fun k ↦ ε (φ k)) atTop (𝓝 0) := by
      refine squeeze_zero (fun k ↦ le_of_lt (hεpos (φ k))) (fun k ↦ ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      calc ε (φ k) ≤ 1 / ((φ k : ℝ) + 1) := hεle (φ k)
        _ ≤ 1 / ((k : ℝ) + 1) := by gcongr; exact_mod_cast hφ_mono.id_le k
    let y : ℕ → Rn n := fun k ↦ matApply (matOne n + ε (φ k) • A₀) (u (φ k))
    have hy_eq : ∀ k, y k = u (φ k) + ε (φ k) • matApply A₀ (u (φ k)) := fun k ↦ by
      simp only [y, matApply_add, matApply_matOne, matApply_smul]
    have hy_tend : Tendsto y atTop (𝓝 u_star) := by
      have hA_tend : Tendsto (fun k ↦ matApply A₀ (u (φ k))) atTop (𝓝 (matApply A₀ u_star)) :=
        (matApply A₀).continuous.continuousAt.tendsto.comp hu_tend
      have hterm : Tendsto (fun k ↦ ε (φ k) • matApply A₀ (u (φ k))) atTop (𝓝 (0 : Rn n)) := by
        simpa using hε_tend.smul hA_tend
      have hy_fn : y = fun k ↦ u (φ k) + ε (φ k) • matApply A₀ (u (φ k)) := funext hy_eq
      rw [hy_fn]; simpa using hu_tend.add hterm
    have hu_star_C : u_star ∈ C := by
      refine ⟨hu_star_sph, ?_⟩
      rw [frontier, hS'.1.isClosed.closure_eq]
      refine ⟨hB (Metric.sphere_subset_closedBall hu_star_sph), ?_⟩
      intro hint
      have hev : ∀ᶠ k in atTop, y k ∈ interior S' :=
        hy_tend.eventually (isOpen_interior.mem_nhds hint)
      rcases hev.exists with ⟨k, hk⟩
      exact hu_nmem (φ k) (interior_subset hk)
    have hneg_star : inner ℝ u_star (matApply A₀ u_star) < -δ / 2 := hneg_C u_star hu_star_C
    let q : ℕ → ℝ := fun k ↦
      2 * inner ℝ (u (φ k)) (matApply A₀ (u (φ k))) + ε (φ k) * ‖matApply A₀ (u (φ k))‖ ^ 2
    have hq_tend : Tendsto q atTop (𝓝 (2 * inner ℝ u_star (matApply A₀ u_star))) := by
      have hA_tend : Tendsto (fun k ↦ matApply A₀ (u (φ k))) atTop (𝓝 (matApply A₀ u_star)) :=
        (matApply A₀).continuous.continuousAt.tendsto.comp hu_tend
      have h1 : Tendsto (fun k ↦ 2 * inner ℝ (u (φ k)) (matApply A₀ (u (φ k)))) atTop
          (𝓝 (2 * inner ℝ u_star (matApply A₀ u_star))) :=
        tendsto_const_nhds.mul (hu_tend.inner hA_tend)
      have h2 : Tendsto (fun k ↦ ε (φ k) * ‖matApply A₀ (u (φ k))‖ ^ 2) atTop (𝓝 0) := by
        simpa using hε_tend.mul ((hA_tend.norm).pow 2)
      simpa [q] using h1.add h2
    have hq_neg : ∀ᶠ k in atTop, q k < 0 :=
      hq_tend.eventually (Iio_mem_nhds (by linarith))
    rcases hq_neg.exists with ⟨k, hk⟩
    have hy_norm_sq : ‖y k‖ ^ 2 < 1 := by
      rw [hy_eq k, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (hεpos (φ k))]
      have hun : ‖u (φ k)‖ = 1 := by
        have := hu_sph (φ k); rwa [Metric.mem_sphere, dist_zero_right] at this
      rw [hun, one_pow]
      have hcalc : 1 + 2 * (ε (φ k) * inner ℝ (u (φ k)) (matApply A₀ (u (φ k)))) +
          (ε (φ k) * ‖matApply A₀ (u (φ k))‖) ^ 2 = 1 + ε (φ k) * q k := by
        dsimp only [q]; ring
      rw [hcalc]
      nlinarith [hεpos (φ k)]
    have hy_norm : ‖y k‖ ≤ 1 := by nlinarith [norm_nonneg (y k)]
    have hy_mem : y k ∈ S' := hB (by rw [Metric.mem_closedBall, dist_zero_right]; exact hy_norm)
    exact hu_nmem (φ k) hy_mem
  -- Choose small `ε ∈ (0, ε₀]` where `det (I + ε A₀) > 1`, contradicting maximality.
  rcases hperturb with ⟨ε₀, hε₀, hpert⟩
  rcases matDet_one_add_smul_bound A₀ with ⟨C, hC_nonneg, hdet_bd⟩
  let M : ℝ := C + 1
  have hM_pos : 0 < M := by linarith
  have htr_pos : 0 < matTrace A₀ := by rw [htrA₀]; positivity
  let ε : ℝ := min ε₀ (min 1 (matTrace A₀ / (2 * M)))
  have hε_pos : 0 < ε := lt_min hε₀ (lt_min one_pos (by positivity))
  have hε_le₀ : ε ≤ ε₀ := min_le_left _ _
  have hε_le1 : ε ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_leM : ε ≤ matTrace A₀ / (2 * M) := (min_le_right _ _).trans (min_le_right _ _)
  have hdet_gt : 1 < matDet (matOne n + ε • A₀) := by
    have hbd := hdet_bd ε (by rw [abs_of_pos hε_pos]; exact hε_le1)
    have hlo : -(C * ε ^ 2) ≤ matDet (matOne n + ε • A₀) - (1 + ε * matTrace A₀) :=
      (abs_le.mp hbd).1
    have hεM : ε * M ≤ matTrace A₀ / 2 := by
      have := mul_le_mul_of_nonneg_right hε_leM (le_of_lt hM_pos)
      calc ε * M ≤ matTrace A₀ / (2 * M) * M := this
        _ = matTrace A₀ / 2 := by field_simp [hM_pos.ne']
    have hCε : C * ε ^ 2 ≤ ε * (matTrace A₀ / 2) := by
      have : C * ε ≤ M * ε := by dsimp only [M]; nlinarith
      nlinarith
    have hεtr : 0 < ε * matTrace A₀ := mul_pos hε_pos htr_pos
    linarith
  have hdet_le := hmax (matOne n + ε • A₀) (hpert ε hε_pos hε_le₀)
  have hgt_abs : 1 < |matDet (matOne n + ε • A₀)| :=
    lt_of_lt_of_le hdet_gt (le_abs_self _)
  linarith

/-- **John's Theorem in `ℝⁿ` (`n ≥ 1`, centrally symmetric convex bodies)**:
Every origin-symmetric convex body `K ⊂ ℝⁿ` admits an invertible linear image `S' = M⁻¹(K)`
with `B_2^n ⊆ S' ⊆ √n • B_2^n`, contact vectors `v : Fin r → S^{n-1} ∩ ∂S'`, and positive
weights `c_s > 0` summing to `n` satisfying `⟨x, y⟩ = ∑ c_s ⟨v_s, x⟩ ⟨v_s, y⟩` and
`|⟨v_s, x⟩| ≤ 1` for all `x ∈ S'`. -/
theorem john_decomposition_symm_nd {n : ℕ} (hn : 1 ≤ n) {S : Set (Rn n)}
    (hS : IsConvexBody S)
    (hS_symm : ∀ x : Rn n, x ∈ S ↔ -x ∈ S) :
    ∃ (M : Rn n ≃L[ℝ] Rn n),
      let S' := M.symm '' S
      Metric.closedBall (0 : Rn n) 1 ⊆ S' ∧
      IsConvexBody S' ∧
      (∀ x : Rn n, x ∈ S' ↔ -x ∈ S') ∧
      (0 : Rn n) ∈ interior S' ∧
      (∀ x ∈ S', ‖x‖ ≤ Real.sqrt (n : ℝ)) ∧
      ∃ (r : ℕ) (v : Fin r → Rn n) (c : Fin r → ℝ),
        n ≤ r ∧
        (∀ s : Fin r, ‖v s‖ = 1 ∧ v s ∈ frontier S') ∧
        (∀ s : Fin r, 0 < c s) ∧
        (∑ s : Fin r, c s = (n : ℝ)) ∧
        (∀ x y : Rn n, inner ℝ x y = ∑ s : Fin r, c s * inner ℝ (v s) x * inner ℝ (v s) y) ∧
        (∀ s : Fin r, ∀ x ∈ S', |inner ℝ (v s) x| ≤ 1) := by
  have hS_zero : (0 : Rn n) ∈ interior S := zero_mem_interior_of_origin_symm hS hS_symm
  let ℳ : Set (Mat n) := {M : Mat n | matApply M '' Metric.closedBall (0 : Rn n) 1 ⊆ S}
  have hℳ_closed : IsClosed ℳ := by
    have hEq : ℳ = ⋂ x ∈ Metric.closedBall (0 : Rn n) 1,
        (fun M : Mat n ↦ matApply M x) ⁻¹' S := by
      ext M; simp [ℳ, Set.subset_def]
    rw [hEq]
    exact isClosed_biInter fun x _ ↦ hS.1.isClosed.preimage (continuous_matApply_fst x)
  have hℳ_bdd : Bornology.IsBounded ℳ := by
    rcases hS.1.isBounded.subset_closedBall (0 : Rn n) with ⟨R₀, hR₀⟩
    have hR₀_nonneg : 0 ≤ R₀ := by
      have := hR₀ (interior_subset hS_zero)
      rwa [Metric.mem_closedBall, dist_zero_right, norm_zero] at this
    refine (Metric.isBounded_closedBall (x := (0 : Mat n)) (r := (n : ℝ) * R₀)).subset fun M hM ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have hcoord : ∀ i j : Fin n, |M (i, j)| ≤ R₀ := by
      intro i j
      let ej : Rn n := WithLp.toLp 2 (Pi.single j (1 : ℝ))
      have hej_norm : ‖ej‖ = 1 := by
        rw [EuclideanSpace.norm_eq]
        have hsum : ∑ k : Fin n, ‖(Pi.single j (1 : ℝ) : Fin n → ℝ) k‖ ^ 2 = 1 := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        change Real.sqrt (∑ k : Fin n, ‖(Pi.single j (1 : ℝ) : Fin n → ℝ) k‖ ^ 2) = 1
        rw [hsum, Real.sqrt_one]
      have hej_mem : ej ∈ Metric.closedBall (0 : Rn n) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, hej_norm]
      have hMej_norm : ‖matApply M ej‖ ≤ R₀ := by
        have := hR₀ (hM ⟨ej, hej_mem, rfl⟩)
        rwa [Metric.mem_closedBall, dist_zero_right] at this
      have hval : (matApply M ej) i = M (i, j) := by
        rw [matApply_apply_coord, Finset.sum_eq_single j]
        · change M (i, j) * (Pi.single j (1 : ℝ) : Fin n → ℝ) j = M (i, j); simp
        · intro k _ hkj
          change M (i, k) * (Pi.single j (1 : ℝ) : Fin n → ℝ) k = 0
          simp [Pi.single_eq_of_ne hkj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      calc |M (i, j)| = |(matApply M ej) i| := by rw [hval]
        _ ≤ ‖matApply M ej‖ := PiLp.norm_apply_le (matApply M ej) i
        _ ≤ R₀ := hMej_norm
    rw [EuclideanSpace.norm_eq]
    have hsq : ∑ p : Fin n × Fin n, ‖M p‖ ^ 2 ≤ ((n : ℝ) * R₀) ^ 2 := by
      have hterm : ∀ p : Fin n × Fin n, ‖M p‖ ^ 2 ≤ R₀ ^ 2 := fun p ↦ by
        rw [Real.norm_eq_abs]; have := hcoord p.1 p.2; nlinarith [abs_nonneg (M p)]
      calc ∑ p : Fin n × Fin n, ‖M p‖ ^ 2
          ≤ ∑ _p : Fin n × Fin n, R₀ ^ 2 := Finset.sum_le_sum fun p _ ↦ hterm p
        _ = (n : ℝ) * (n : ℝ) * R₀ ^ 2 := by simp [mul_assoc]
        _ = ((n : ℝ) * R₀) ^ 2 := by ring
    calc Real.sqrt (∑ p : Fin n × Fin n, ‖M p‖ ^ 2)
        ≤ Real.sqrt (((n : ℝ) * R₀) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = (n : ℝ) * R₀ := Real.sqrt_sq (by positivity)
  have hℳ_comp : IsCompact ℳ := Metric.isCompact_of_isClosed_isBounded hℳ_closed hℳ_bdd
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hS_zero
  rcases hS_zero with ⟨r₀, hr₀, hr₀_ball⟩
  let r₁ : ℝ := r₀ / 2
  have hr₁_pos : 0 < r₁ := by positivity
  have hr₁_mem : r₁ • matOne n ∈ ℳ := by
    rintro _ ⟨x, hx, rfl⟩
    rw [matApply_smul, matApply_matOne]
    apply hr₀_ball
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr₁_pos]
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    dsimp only [r₁]; nlinarith [norm_nonneg x]
  obtain ⟨Mstar, hMstar_mem, hMstar_max⟩ :=
    hℳ_comp.exists_isMaxOn ⟨r₁ • matOne n, hr₁_mem⟩
      (continuous_abs.comp continuous_matDet).continuousOn
  have hdet_pos : 0 < |matDet Mstar| := by
    have h1 : |matDet (r₁ • matOne n)| ≤ |matDet Mstar| := hMstar_max hr₁_mem
    rw [matDet_smul, matDet_matOne, mul_one, abs_of_pos (pow_pos hr₁_pos n)] at h1
    exact lt_of_lt_of_le (pow_pos hr₁_pos n) h1
  have hdet_ne : matDet Mstar ≠ 0 := abs_pos.mp hdet_pos
  let M : Rn n ≃L[ℝ] Rn n := matEquiv Mstar hdet_ne
  let S' : Set (Rn n) := M.symm '' S
  have hB : Metric.closedBall (0 : Rn n) 1 ⊆ S' := by
    intro x hx
    exact ⟨M x, hMstar_mem ⟨x, hx, rfl⟩, M.symm_apply_apply x⟩
  have hS' : IsConvexBody S' := isConvexBody_image_linearEquiv hS M.symm
  have hS'_symm : ∀ x : Rn n, x ∈ S' ↔ -x ∈ S' := by
    intro x; constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨-y, (hS_symm y).mp hy, map_neg M.symm y⟩
    · rintro ⟨y, hy, hyx⟩
      refine ⟨-y, (hS_symm y).mp hy, ?_⟩; rw [map_neg, hyx, neg_neg]
  have hS'_zero : (0 : Rn n) ∈ interior S' := by
    have hsub : Metric.ball (0 : Rn n) 1 ⊆ S' := Metric.ball_subset_closedBall.trans hB
    exact mem_interior.mpr ⟨Metric.ball (0 : Rn n) 1, hsub, isOpen_ball,
      Metric.mem_ball_self zero_lt_one⟩
  have hmax_S' : ∀ T : Mat n, matApply T '' Metric.closedBall (0 : Rn n) 1 ⊆ S' → |matDet T| ≤ 1 := by
    intro T hT
    have hMT_mem : ofMat (toMat Mstar * toMat T) ∈ ℳ := by
      rintro _ ⟨x, hx, rfl⟩
      rw [matApply_mul]
      rcases hT ⟨x, hx, rfl⟩ with ⟨y, hy, hyEq⟩
      have : matApply Mstar (matApply T x) = y := by
        change M (matApply T x) = y; rw [← hyEq, M.apply_symm_apply]
      rwa [this]
    have hle : |matDet (ofMat (toMat Mstar * toMat T))| ≤ |matDet Mstar| := hMstar_max hMT_mem
    rw [matDet_mul, abs_mul] at hle
    nlinarith
  have hmem_hull := one_div_n_matOne_mem_convexHull_contact hn hS' hS'_zero hB hmax_S'
  obtain ⟨ι, hfin, z, w, hz_range, _, hw_pos, hw_sum, hz_comb⟩ :=
    eq_pos_convex_span_of_mem_convexHull hmem_hull
  let r : ℕ := Fintype.card ι
  let e : Fin r ≃ ι := (Fintype.equivFin ι).symm
  have hex_v : ∀ s : Fin r, ∃ u : Rn n, u ∈ Metric.sphere (0 : Rn n) 1 ∩ frontier S' ∧
      rankOne u = z (e s) := fun s ↦ hz_range ⟨e s, rfl⟩
  choose v hv_mem hv_eq using hex_v
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let c : Fin r → ℝ := fun s ↦ (n : ℝ) * w (e s)
  have hc_pos : ∀ s : Fin r, 0 < c s := fun s ↦ mul_pos hn_pos (hw_pos (e s))
  have hc_sum : ∑ s : Fin r, c s = (n : ℝ) := by
    dsimp only [c]
    rw [← Finset.mul_sum, Equiv.sum_comp e w, hw_sum, mul_one]
  have hmat_sum : ∑ s : Fin r, c s • rankOne (v s) = matOne n := by
    have h1 : ∑ s : Fin r, c s • rankOne (v s) = (n : ℝ) • ∑ s : Fin r, w (e s) • z (e s) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      dsimp only [c]; rw [hv_eq s, mul_smul]
    rw [h1, Equiv.sum_comp e (fun i ↦ w i • z i), hz_comb, smul_smul]
    field_simp [hn_pos.ne']; exact one_smul ℝ (matOne n)
  have hv_spec : ∀ s : Fin r, ‖v s‖ = 1 ∧ v s ∈ frontier S' := fun s ↦
    ⟨by have := (hv_mem s).1; rwa [Metric.mem_sphere, dist_zero_right] at this, (hv_mem s).2⟩
  have hdecomp : ∀ x y : Rn n,
      inner ℝ x y = ∑ s : Fin r, c s * inner ℝ (v s) x * inner ℝ (v s) y := by
    intro x y
    have hcoord : ∀ i j : Fin n,
        ∑ s : Fin r, c s * (v s i * v s j) = if i = j then (1 : ℝ) else 0 := by
      intro i j
      have h := congr_arg (fun X : Mat n ↦ X (i, j)) hmat_sum
      have hlhs : (∑ s : Fin r, c s • rankOne (v s)) (i, j) =
          ∑ s : Fin r, c s * (v s i * v s j) := by simp [rankOne]
      have hrhs : matOne n (i, j) = if i = j then (1 : ℝ) else 0 := by
        simp [matOne, ofMat, Matrix.one_apply]
      dsimp only at h
      rw [hlhs, hrhs] at h; exact h
    calc inner ℝ x y
        = ∑ i : Fin n, x i * y i := inner_eq_sum x y
      _ = ∑ i : Fin n, ∑ j : Fin n, (if i = j then (1 : ℝ) else 0) * (x i * y j) := by
            refine Finset.sum_congr rfl fun i _ ↦ by simp
      _ = ∑ i : Fin n, ∑ j : Fin n, (∑ s : Fin r, c s * (v s i * v s j)) * (x i * y j) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
              rw [hcoord i j]
      _ = ∑ s : Fin r, c s * (∑ i : Fin n, v s i * x i) * (∑ j : Fin n, v s j * y j) := by
            simp_rw [Finset.sum_mul]
            trans (∑ i : Fin n, ∑ s : Fin r, ∑ j : Fin n, c s * (v s i * v s j) * (x i * y j))
            · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              calc ∑ i : Fin n, ∑ j : Fin n, c s * (v s i * v s j) * (x i * y j)
                  = ∑ i : Fin n, (c s * (v s i * x i)) * ∑ j : Fin n, v s j * y j := by
                      refine Finset.sum_congr rfl fun i _ ↦ ?_
                      rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl fun j _ ↦ by ring
                _ = (∑ i : Fin n, c s * (v s i * x i)) * ∑ j : Fin n, v s j * y j := by
                      rw [Finset.sum_mul]
                _ = c s * (∑ i : Fin n, v s i * x i) * ∑ j : Fin n, v s j * y j := by
                      rw [← Finset.mul_sum]
      _ = ∑ s : Fin r, c s * inner ℝ (v s) x * inner ℝ (v s) y := by
            refine Finset.sum_congr rfl fun s _ ↦ by
              rw [inner_eq_sum (v s) x, inner_eq_sum (v s) y]
  have hr_ge : n ≤ r := by
    by_contra hlt; push Not at hlt
    let L : Rn n →ₗ[ℝ] (Fin r → ℝ) :=
      { toFun := fun x s ↦ inner ℝ (v s) x
        map_add' := fun x y ↦ by ext s; exact inner_add_right (v s) x y
        map_smul' := fun a x ↦ by ext s; simp [inner_smul_right] }
    have hker : LinearMap.ker L ≠ ⊥ := by
      intro hbot
      have hle : Module.finrank ℝ (Rn n) ≤ Module.finrank ℝ (Fin r → ℝ) :=
        LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)
      rw [finrank_euclideanSpace_fin, Module.finrank_fin_fun] at hle; omega
    obtain ⟨x, hxker, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    have hzero : ∀ s : Fin r, inner ℝ (v s) x = 0 := fun s ↦
      congr_fun (LinearMap.mem_ker.mp hxker) s
    have hxx : inner ℝ x x = 0 := by
      rw [hdecomp x x]; exact Finset.sum_eq_zero fun s _ ↦ by simp [hzero s]
    exact hxne (inner_self_eq_zero.mp hxx)
  have hsupport : ∀ s : Fin r, ∀ x ∈ S', |inner ℝ (v s) x| ≤ 1 := fun s ↦
    contact_abs_inner_le_one hS' hS'_symm hS'_zero hB (hv_spec s).1 (hv_spec s).2
  have houter : ∀ x ∈ S', ‖x‖ ≤ Real.sqrt (n : ℝ) := by
    intro x hx
    have hsq : ‖x‖ ^ 2 ≤ (n : ℝ) := by
      rw [← real_inner_self_eq_norm_sq, hdecomp x x]
      calc ∑ s : Fin r, c s * inner ℝ (v s) x * inner ℝ (v s) x
          = ∑ s : Fin r, c s * (inner ℝ (v s) x) ^ 2 := by
              refine Finset.sum_congr rfl fun s _ ↦ by ring
        _ ≤ ∑ s : Fin r, c s * 1 := by
              refine Finset.sum_le_sum fun s _ ↦ ?_
              have hle : |inner ℝ (v s) x| ≤ 1 := hsupport s x hx
              have hsq1 : (inner ℝ (v s) x) ^ 2 ≤ 1 := by
                rw [← sq_abs]; nlinarith [abs_nonneg (inner ℝ (v s) x)]
              exact mul_le_mul_of_nonneg_left hsq1 (hc_pos s).le
        _ = (n : ℝ) := by simp [hc_sum]
    calc ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
      _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hsq
  exact ⟨M, hB, hS', hS'_symm, hS'_zero, houter, r, v, c, hr_ge, hv_spec, hc_pos, hc_sum,
    hdecomp, hsupport⟩

/-! ### Householder orthogonal alignment of a Euclidean-longest point with `R • e₀` -/

/-- Householder reflection across `w⊥` for nonzero `w : Rn n`, as a linear isometry equivalence. -/
def householder {n : ℕ} (w : Rn n) (hw : w ≠ 0) : Rn n ≃ₗᵢ[ℝ] Rn n :=
  let f : Rn n →ₗ[ℝ] Rn n :=
    { toFun := fun x ↦ x - (2 * inner ℝ w x / ‖w‖ ^ 2) • w
      map_add' := fun x y ↦ by
        rw [inner_add_right, mul_add, add_div, add_smul]; abel
      map_smul' := fun a x ↦ by
        simp only [RingHom.id_apply, inner_smul_right, smul_sub]
        congr 1; rw [smul_smul]; congr 1; ring }
  have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  have hnorm : ∀ x : Rn n, ‖f x‖ = ‖x‖ := by
    intro x
    have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
      have hfx : f x = x - (2 * inner ℝ w x / ‖w‖ ^ 2) • w := rfl
      rw [hfx, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_comm x w]
      field_simp [hw2]; ring
    nlinarith [norm_nonneg (f x), norm_nonneg x]
  have hinv : ∀ x : Rn n, f (f x) = x := by
    intro x
    have hfx : f x = x - (2 * inner ℝ w x / ‖w‖ ^ 2) • w := rfl
    have hffx : f (f x) = (x - (2 * inner ℝ w x / ‖w‖ ^ 2) • w) -
      (2 * inner ℝ w (x - (2 * inner ℝ w x / ‖w‖ ^ 2) • w) / ‖w‖ ^ 2) • w := rfl
    rw [hffx, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    have hcoeff : 2 * (inner ℝ w x - 2 * inner ℝ w x / ‖w‖ ^ 2 * ‖w‖ ^ 2) / ‖w‖ ^ 2 =
        -(2 * inner ℝ w x / ‖w‖ ^ 2) := by
      field_simp [hw2]; ring
    rw [hcoeff, neg_smul, sub_neg_eq_add, sub_add_cancel]
  { toLinearEquiv := LinearEquiv.ofLinearMap f f (LinearMap.ext hinv) (LinearMap.ext hinv)
    norm_map' := hnorm }

/-- Given any two unit vectors `u, e : Rn n`, there exists an orthogonal isometry mapping `u` to `e`. -/
lemma exists_isometry_map_unit {n : ℕ} (u e : Rn n) (hu : ‖u‖ = 1) (he : ‖e‖ = 1) :
    ∃ Q : Rn n ≃ₗᵢ[ℝ] Rn n, Q u = e := by
  by_cases hue : u = e
  · exact ⟨LinearIsometryEquiv.refl ℝ (Rn n), by simp [hue]⟩
  · have hw : u - e ≠ 0 := sub_ne_zero.mpr hue
    refine ⟨householder (u - e) hw, ?_⟩
    change u - (2 * inner ℝ (u - e) u / ‖u - e‖ ^ 2) • (u - e) = e
    have hden : ‖u - e‖ ^ 2 = 2 * (1 - inner ℝ e u) := by
      rw [norm_sub_sq_real, hu, he, real_inner_comm]; ring
    have hnum : 2 * inner ℝ (u - e) u = 2 * (1 - inner ℝ e u) := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, hu]; ring
    have hden_ne : ‖u - e‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
    rw [hnum, ← hden, div_self hden_ne, one_smul, sub_sub_cancel]

/-- **Lemma 1 of `PROOF.md` (John's Position + Aligned Extremal Axis)**:
Every origin-symmetric convex body `K ⊂ ℝⁿ` (`n ≥ 1`) admits an invertible linear image
`K' = T(K)` in John's position with circumradius `R = max_{x ∈ K'} ‖x‖ ∈ [1, √n]` attained at
`± R • e₀ ∈ K'`, together with its John contact decomposition. -/
theorem exists_john_aligned_max {n : ℕ} (hn : 1 ≤ n) {K : Set (Rn n)}
    (hK : IsConvexBody K) (hK_symm : ∀ x : Rn n, x ∈ K ↔ -x ∈ K) :
    let e₀ : Rn n := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
    ∃ (T : Rn n ≃L[ℝ] Rn n) (R : ℝ),
      let K' := T '' K
      1 ≤ R ∧ R ≤ Real.sqrt (n : ℝ) ∧
      Metric.closedBall (0 : Rn n) 1 ⊆ K' ∧
      IsConvexBody K' ∧
      (∀ x : Rn n, x ∈ K' ↔ -x ∈ K') ∧
      (R • e₀ ∈ K') ∧ (-(R • e₀) ∈ K') ∧
      (∀ x ∈ K', ‖x‖ ≤ R) ∧
      ∃ (r : ℕ) (v : Fin r → Rn n) (c : Fin r → ℝ),
        (∀ s : Fin r, ‖v s‖ = 1) ∧
        (∀ s : Fin r, 0 < c s) ∧
        (∑ s : Fin r, c s = (n : ℝ)) ∧
        (∀ x y : Rn n, inner ℝ x y = ∑ s : Fin r, c s * inner ℝ (v s) x * inner ℝ (v s) y) ∧
        (∀ s : Fin r, ∀ x ∈ K', |inner ℝ (v s) x| ≤ 1) := by
  intro e₀
  obtain ⟨M, hB, hS', hS'_symm, _, houter, r, v, c, _, hv_spec, hc_pos, hc_sum,
    hdecomp, hsupport⟩ := john_decomposition_symm_nd hn hK hK_symm
  let S' : Set (Rn n) := M.symm '' K
  obtain ⟨x_max, hx_max_mem, hx_max⟩ :=
    hS'.isCompact.exists_isMaxOn hS'.nonempty continuous_norm.continuousOn
  let R : ℝ := ‖x_max‖
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hR_ge1 : 1 ≤ R := by
    have he₀_mem : e₀ ∈ S' := hB (by rw [Metric.mem_closedBall, dist_zero_right, he₀_norm])
    have hle : ‖e₀‖ ≤ R := hx_max he₀_mem
    rwa [he₀_norm] at hle
  have hR_le : R ≤ Real.sqrt (n : ℝ) := houter x_max hx_max_mem
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge1
  let u_max : Rn n := R⁻¹ • x_max
  have hu_norm : ‖u_max‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos), inv_mul_cancel₀ hR_pos.ne']
  obtain ⟨Q, hQu⟩ := exists_isometry_map_unit u_max e₀ hu_norm he₀_norm
  let T : Rn n ≃L[ℝ] Rn n := M.symm.trans Q.toContinuousLinearEquiv
  have hK'_eq : T '' K = Q '' S' := by
    ext y; simp [S', T, Set.mem_image]
  have hQ_xmax : Q x_max = R • e₀ := by
    have h1 : x_max = R • u_max := by simp [u_max, smul_smul, mul_inv_cancel₀ hR_pos.ne']
    rw [h1, map_smul, hQu]
  refine ⟨T, R, hR_ge1, hR_le, ?_, ?_, ?_, ?_, ?_, ?_, r, fun s ↦ Q (v s), c, ?_, hc_pos,
    hc_sum, ?_, ?_⟩
  · -- B_2^n ⊆ K'
    intro y hy
    rw [hK'_eq]
    refine ⟨Q.symm y, hB ?_, Q.apply_symm_apply y⟩
    rw [Metric.mem_closedBall, dist_zero_right, Q.symm.norm_map]
    rwa [Metric.mem_closedBall, dist_zero_right] at hy
  · -- IsConvexBody K'
    exact isConvexBody_image_linearEquiv hK T
  · -- Origin symmetry
    intro y
    rw [hK'_eq]; constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨-z, (hS'_symm z).mp hz, map_neg Q z⟩
    · rintro ⟨z, hz, hzy⟩; refine ⟨-z, (hS'_symm z).mp hz, ?_⟩; rw [map_neg, hzy, neg_neg]
  · -- R • e₀ ∈ K'
    rw [hK'_eq, ← hQ_xmax]; exact ⟨x_max, hx_max_mem, rfl⟩
  · -- -(R • e₀) ∈ K'
    rw [hK'_eq, ← hQ_xmax, ← map_neg]; exact ⟨-x_max, (hS'_symm x_max).mp hx_max_mem, rfl⟩
  · -- ∀ x ∈ K', ‖x‖ ≤ R
    intro y hy
    rw [hK'_eq] at hy
    rcases hy with ⟨z, hz, rfl⟩
    rw [Q.norm_map]
    exact hx_max hz
  · -- ‖Q (v s)‖ = 1
    intro s; rw [Q.norm_map]; exact (hv_spec s).1
  · -- Resolution of identity
    intro x y
    calc inner ℝ x y = inner ℝ (Q.symm x) (Q.symm y) := (Q.symm.inner_map_map x y).symm
      _ = ∑ s : Fin r, c s * inner ℝ (v s) (Q.symm x) * inner ℝ (v s) (Q.symm y) :=
            hdecomp (Q.symm x) (Q.symm y)
      _ = ∑ s : Fin r, c s * inner ℝ (Q (v s)) x * inner ℝ (Q (v s)) y := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            have h1 : inner ℝ (Q (v s)) x = inner ℝ (v s) (Q.symm x) := by
              rw [← Q.inner_map_map (v s) (Q.symm x), Q.apply_symm_apply]
            have h2 : inner ℝ (Q (v s)) y = inner ℝ (v s) (Q.symm y) := by
              rw [← Q.inner_map_map (v s) (Q.symm y), Q.apply_symm_apply]
            rw [h1, h2]
  · -- Support inequality |⟨Q (v s), x⟩| ≤ 1
    intro s y hy
    rw [hK'_eq] at hy
    rcases hy with ⟨z, hz, rfl⟩
    rw [Q.inner_map_map]
    exact hsupport s z hz

end

end JohnNd
end Hadwiger4D
