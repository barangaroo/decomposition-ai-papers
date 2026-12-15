import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Projection

/-!
# Theorem A1: Unconditional All-Dimension Bistochastic Quantum Wielandt Law

Formalizes Theorem A1 of `AMPLIFICATION_REPORT.md` for every abstract dimension `D : ℕ`
and every finite Kraus family `K : ι → Matrix (Fin D) (Fin D) ℂ` of a bistochastic quantum channel
(`∑ α, (K α)ᴴ * (K α) = 1` and `∑ α, (K α) * (K α)ᴴ = 1`), with arbitrary Kraus rank and allowing
completely singular Kraus spans (`det(M) = 0` for all `M ∈ S`).

## Main Results
- `krausSpanPow_finrank_mono`: `finrank ℂ (S^k) ≤ finrank ℂ (S^(k+1))` for all `k : ℕ`.
- `krausSpanPow_plateau_forever`: if `finrank ℂ (S^(k+1)) = finrank ℂ (S^k)`, then
  `finrank ℂ (S^(k+m)) = finrank ℂ (S^k)` for every `m : ℕ` (proved purely via left/right
  amplified bistochastic channels `PhiL`, `PhiR` and orthogonal projections, without needing
  Wedderburn–Artin).
- `theoremA1_bistochastic_strict_growth`: if `S` is eventually injective (`∃ N, S^N = ⊤`), then
  `finrank ℂ (S^k) < finrank ℂ (S^(k+1))` whenever `S^k ≠ ⊤`.
- `theoremA1_bistochastic_wielandt_bound`: for any eventually injective bistochastic Kraus system,
  `S^(D * D - finrank ℂ (S^1) + 1) = ⊤` (and `S^(D * D - 1) = ⊤` whenever `2 ≤ finrank ℂ (S^1)`).
-/

open scoped BigOperators ComplexOrder Matrix InnerProductSpace

namespace BistochasticWielandt

variable {D : ℕ}

/-- Hilbert–Schmidt Euclidean space `ℂ^(D × D)` representing `Matrix (Fin D) (Fin D) ℂ`. -/
abbrev HS (D : ℕ) := EuclideanSpace ℂ (Fin D × Fin D)

/-- Endomorphism ring `End_ℂ(HS D)` where `*` is linear-map composition and `1` is identity. -/
abbrev EndHS (D : ℕ) := Module.End ℂ (HS D)

/-- Linear equivalence vectorizing `Matrix (Fin D) (Fin D) ℂ` into `HS D`. -/
noncomputable def toHS : Matrix (Fin D) (Fin D) ℂ ≃ₗ[ℂ] HS D where
  toFun A := WithLp.toLp 2 (fun p : Fin D × Fin D ↦ A p.1 p.2)
  invFun v i j := v.ofLp (i, j)
  map_add' _ _ := by ext ⟨_, _⟩; rfl
  map_smul' _ _ := by ext ⟨_, _⟩; rfl
  left_inv _ := by ext _ _; rfl
  right_inv _ := by ext ⟨_, _⟩; rfl

@[simp] lemma toHS_apply (A : Matrix (Fin D) (Fin D) ℂ) (i j : Fin D) :
    (toHS A).ofLp (i, j) = A i j := rfl

@[simp] lemma toHS_symm_apply (v : HS D) (i j : Fin D) :
    toHS.symm v i j = v.ofLp (i, j) := rfl

/-- Left matrix multiplication as a `ℂ`-linear map on `Matrix (Fin D) (Fin D) ℂ`. -/
def mulLeftMat (A : Matrix (Fin D) (Fin D) ℂ) :
    Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ where
  toFun X := A * X
  map_add' _ _ := Matrix.mul_add _ _ _
  map_smul' _ _ := Matrix.mul_smul _ _ _

/-- Right matrix multiplication as a `ℂ`-linear map on `Matrix (Fin D) (Fin D) ℂ`. -/
def mulRightMat (A : Matrix (Fin D) (Fin D) ℂ) :
    Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ where
  toFun X := X * A
  map_add' _ _ := Matrix.add_mul _ _ _
  map_smul' _ _ := Matrix.smul_mul _ _ _

/-- Recursive Kraus-word span `S^k ⊆ M_D(ℂ)` (`S^0 = ℂ·I_D`, `S^(k+1) = S · S^k`). -/
def krausSpanPow {ι : Type*} (K : ι → Matrix (Fin D) (Fin D) ℂ) :
    ℕ → Submodule ℂ (Matrix (Fin D) (Fin D) ℂ)
  | 0 => Submodule.span ℂ {(1 : Matrix (Fin D) (Fin D) ℂ)}
  | k + 1 => ⨆ α : ι, (krausSpanPow K k).map (mulLeftMat (K α))

lemma krausSpanPow_one {ι : Type*} (K : ι → Matrix (Fin D) (Fin D) ℂ) :
    krausSpanPow K 1 = Submodule.span ℂ (Set.range K) := by
  simp only [krausSpanPow, Submodule.map_span, Set.image_singleton, mulLeftMat,
    LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_one]
  rw [← Submodule.span_iUnion]
  congr 1
  ext X
  simp [eq_comm]

lemma mulLeftMat_comp_mulRightMat (A B : Matrix (Fin D) (Fin D) ℂ) :
    (mulLeftMat A).comp (mulRightMat B) = (mulRightMat B).comp (mulLeftMat A) := by
  ext X i j
  simp [mulLeftMat, mulRightMat, Matrix.mul_assoc]

/-- `S · S^k = S^k · S` for every `k : ℕ`. -/
lemma krausSpanPow_succ_eq_right {ι : Type*} (K : ι → Matrix (Fin D) (Fin D) ℂ) :
    ∀ k : ℕ, krausSpanPow K (k + 1) = ⨆ β : ι, (krausSpanPow K k).map (mulRightMat (K β))
  | 0 => by
    simp only [krausSpanPow, Submodule.map_span, Set.image_singleton,
      mulLeftMat, mulRightMat, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_one, Matrix.one_mul]
  | k + 1 => by
    change ⨆ α : ι, (krausSpanPow K (k + 1)).map (mulLeftMat (K α)) =
      ⨆ β : ι, (krausSpanPow K (k + 1)).map (mulRightMat (K β))
    conv_lhs =>
      arg 1; ext α
      rw [krausSpanPow_succ_eq_right K k, Submodule.map_iSup]
    simp_rw [← Submodule.map_comp, mulLeftMat_comp_mulRightMat, Submodule.map_comp]
    rw [iSup_comm]
    simp_rw [← Submodule.map_iSup]
    rfl

/-- Left multiplication operator `L_A ∈ End_ℂ(HS D)`. -/
noncomputable def LOp (A : Matrix (Fin D) (Fin D) ℂ) : EndHS D :=
  (toHS.toLinearMap.comp (mulLeftMat A)).comp toHS.symm.toLinearMap

/-- Right multiplication operator `R_A ∈ End_ℂ(HS D)`. -/
noncomputable def ROp (A : Matrix (Fin D) (Fin D) ℂ) : EndHS D :=
  (toHS.toLinearMap.comp (mulRightMat A)).comp toHS.symm.toLinearMap

lemma LOp_apply (A : Matrix (Fin D) (Fin D) ℂ) (v : HS D) (i j : Fin D) :
    (LOp A v).ofLp (i, j) = ∑ l : Fin D, A i l * v.ofLp (l, j) := by
  simp [LOp, mulLeftMat, Matrix.mul_apply]

lemma ROp_apply (A : Matrix (Fin D) (Fin D) ℂ) (v : HS D) (i j : Fin D) :
    (ROp A v).ofLp (i, j) = ∑ l : Fin D, v.ofLp (i, l) * A l j := by
  simp [ROp, mulRightMat, Matrix.mul_apply]

lemma LOp_one : LOp (1 : Matrix (Fin D) (Fin D) ℂ) = 1 := by
  ext v ⟨i, j⟩
  simp [LOp, mulLeftMat]

lemma ROp_one : ROp (1 : Matrix (Fin D) (Fin D) ℂ) = 1 := by
  ext v ⟨i, j⟩
  simp [ROp, mulRightMat]

lemma LOp_mul (A B : Matrix (Fin D) (Fin D) ℂ) : LOp (A * B) = LOp A * LOp B := by
  ext v ⟨i, j⟩
  simp [LOp, mulLeftMat, Matrix.mul_assoc]

lemma ROp_mul (A B : Matrix (Fin D) (Fin D) ℂ) : ROp (A * B) = ROp B * ROp A := by
  ext v ⟨i, j⟩
  simp [ROp, mulRightMat, Matrix.mul_assoc]

lemma LOp_add (A B : Matrix (Fin D) (Fin D) ℂ) : LOp (A + B) = LOp A + LOp B := by
  ext v ⟨i, j⟩
  simp [LOp, mulLeftMat, Matrix.add_mul]

lemma ROp_add (A B : Matrix (Fin D) (Fin D) ℂ) : ROp (A + B) = ROp A + ROp B := by
  ext v ⟨i, j⟩
  simp [ROp, mulRightMat, Matrix.mul_add]

lemma LOp_sum {κ : Type*} (s : Finset κ) (f : κ → Matrix (Fin D) (Fin D) ℂ) :
    LOp (∑ a ∈ s, f a) = ∑ a ∈ s, LOp (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext v ⟨i, j⟩; simp [LOp, mulLeftMat]
  | @insert a s ha ih => rw [Finset.sum_insert ha, LOp_add, ih, Finset.sum_insert ha]

lemma ROp_sum {κ : Type*} (s : Finset κ) (f : κ → Matrix (Fin D) (Fin D) ℂ) :
    ROp (∑ a ∈ s, f a) = ∑ a ∈ s, ROp (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext v ⟨i, j⟩; simp [ROp, mulRightMat]
  | @insert a s ha ih => rw [Finset.sum_insert ha, ROp_add, ih, Finset.sum_insert ha]

lemma LOp_mul_ROp (A B : Matrix (Fin D) (Fin D) ℂ) :
    LOp A * ROp B = ROp B * LOp A := by
  ext v ⟨i, j⟩
  simp [LOp, ROp, mulLeftMat, mulRightMat, Matrix.mul_assoc]

lemma LOp_adjoint (A : Matrix (Fin D) (Fin D) ℂ) :
    LinearMap.adjoint (LOp A) = LOp Aᴴ := by
  symm
  rw [LinearMap.eq_adjoint_iff]
  intro u v
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply, LOp_apply, Fintype.sum_prod_type]
  simp_rw [star_sum, Finset.mul_sum, Finset.sum_mul, Matrix.conjTranspose_apply, star_mul',
    star_star]
  trans ∑ i : Fin D, ∑ l : Fin D, ∑ j : Fin D,
      v.ofLp (i, j) * (A l i * star (u.ofLp (l, j)))
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_assoc, mul_comm (v.ofLp (i, j)) (A l i)]

lemma ROp_adjoint (A : Matrix (Fin D) (Fin D) ℂ) :
    LinearMap.adjoint (ROp A) = ROp Aᴴ := by
  symm
  rw [LinearMap.eq_adjoint_iff]
  intro u v
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply, ROp_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [star_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.conjTranspose_apply, star_mul', star_star]
  ring

lemma adjoint_mul_end (A B : EndHS D) :
    LinearMap.adjoint (A * B) = LinearMap.adjoint B * LinearMap.adjoint A :=
  LinearMap.adjoint_comp A B

lemma trace_mul_comm_end (A B : EndHS D) :
    LinearMap.trace ℂ (HS D) (A * B) = LinearMap.trace ℂ (HS D) (B * A) :=
  LinearMap.trace_comp_comm' B A

/-- Left-amplified channel `Φ_L(T) = ∑ α, L_{K_α} * T * L_{K_α}^*`. -/
noncomputable def PhiL {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin D) (Fin D) ℂ) (T : EndHS D) :
    EndHS D :=
  ∑ α : ι, LOp (K α) * T * LinearMap.adjoint (LOp (K α))

/-- Right-amplified channel `Φ_R(T) = ∑ α, R_{K_α} * T * R_{K_α}^*`. -/
noncomputable def PhiR {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin D) (Fin D) ℂ) (T : EndHS D) :
    EndHS D :=
  ∑ α : ι, ROp (K α) * T * LinearMap.adjoint (ROp (K α))

lemma sum_LOp_mul_adj {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin D) (Fin D) ℂ)
    (hUnital : ∑ α : ι, K α * (K α)ᴴ = 1) :
    ∑ α : ι, LOp (K α) * LinearMap.adjoint (LOp (K α)) = 1 := by
  simp_rw [LOp_adjoint, ← LOp_mul, ← LOp_sum, hUnital, LOp_one]

lemma sum_adj_mul_LOp {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin D) (Fin D) ℂ)
    (hTP : ∑ α : ι, (K α)ᴴ * K α = 1) :
    ∑ α : ι, LinearMap.adjoint (LOp (K α)) * LOp (K α) = 1 := by
  simp_rw [LOp_adjoint, ← LOp_mul, ← LOp_sum, hTP, LOp_one]

lemma sum_ROp_mul_adj {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin D) (Fin D) ℂ)
    (hTP : ∑ α : ι, (K α)ᴴ * K α = 1) :
    ∑ α : ι, ROp (K α) * LinearMap.adjoint (ROp (K α)) = 1 := by
  simp_rw [ROp_adjoint, ← ROp_mul, ← ROp_sum, hTP, ROp_one]

lemma sum_adj_mul_ROp {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin D) (Fin D) ℂ)
    (hUnital : ∑ α : ι, K α * (K α)ᴴ = 1) :
    ∑ α : ι, LinearMap.adjoint (ROp (K α)) * ROp (K α) = 1 := by
  simp_rw [ROp_adjoint, ← ROp_mul, ← ROp_sum, hUnital, ROp_one]

lemma trace_PhiL {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin D) (Fin D) ℂ)
    (hTP : ∑ α : ι, (K α)ᴴ * K α = 1) (T : EndHS D) :
    LinearMap.trace ℂ (HS D) (PhiL K T) = LinearMap.trace ℂ (HS D) T := by
  unfold PhiL
  rw [map_sum]
  have h1 : ∀ α : ι, LinearMap.trace ℂ (HS D) (LOp (K α) * T * LinearMap.adjoint (LOp (K α))) =
      LinearMap.trace ℂ (HS D) ((LinearMap.adjoint (LOp (K α)) * LOp (K α)) * T) := fun α ↦ by
    rw [trace_mul_comm_end (LOp (K α) * T) (LinearMap.adjoint (LOp (K α))), ← mul_assoc]
  simp_rw [h1, ← map_sum, ← Finset.sum_mul, sum_adj_mul_LOp K hTP, one_mul]

/-- Orthogonal projection `P_V ∈ End_ℂ(HS D)` onto any submodule `V ≤ HS D`. -/
noncomputable def orthProj (V : Submodule ℂ (HS D)) : EndHS D :=
  V.starProjection.toLinearMap

lemma orthProj_isProj (V : Submodule ℂ (HS D)) : LinearMap.IsProj V (orthProj V) :=
  ⟨fun y ↦ Submodule.starProjection_apply_mem V y,
   fun _ hx ↦ V.starProjection_eq_self_iff.mpr hx⟩

lemma orthProj_mul_self (V : Submodule ℂ (HS D)) :
    orthProj V * orthProj V = orthProj V := by
  refine LinearMap.ext fun x ↦ ?_
  exact (orthProj_isProj V).map_id _ ((orthProj_isProj V).map_mem x)

lemma orthProj_adjoint (V : Submodule ℂ (HS D)) :
    LinearMap.adjoint (orthProj V) = orthProj V := by
  symm
  rw [LinearMap.eq_adjoint_iff]
  intro u v
  have hu : u - orthProj V u ∈ Vᗮ := Submodule.sub_starProjection_mem_orthogonal u
  have hv : v - orthProj V v ∈ Vᗮ := Submodule.sub_starProjection_mem_orthogonal v
  have h1 : ⟪orthProj V u, v - orthProj V v⟫_ℂ = 0 := by
    rw [← inner_conj_symm]
    have h0 : ⟪v - orthProj V v, orthProj V u⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal' _ _).mp hv _ (Submodule.starProjection_apply_mem V u)
    rw [h0, map_zero]
  have h2 : ⟪u - orthProj V u, orthProj V v⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal' _ _).mp hu _ (Submodule.starProjection_apply_mem V v)
  rw [inner_sub_right] at h1
  rw [inner_sub_left] at h2
  rw [sub_eq_zero.mp h1, sub_eq_zero.mp h2]

lemma trace_orthProj (V : Submodule ℂ (HS D)) :
    LinearMap.trace ℂ (HS D) (orthProj V) = (Module.finrank ℂ V : ℂ) :=
  (orthProj_isProj V).trace

lemma orthProj_mul_of_mapsTo {V W : Submodule ℂ (HS D)} {A : EndHS D}
    (h : V.map A ≤ W) : orthProj W * A * orthProj V = A * orthProj V := by
  refine LinearMap.ext fun x ↦ ?_
  have hmem : A (orthProj V x) ∈ W := h ⟨orthProj V x, Submodule.starProjection_apply_mem V x, rfl⟩
  exact W.starProjection_eq_self_iff.mpr hmem

/-- Trace of a linear operator on `HS D` equals the sum of diagonal inner products in the
standard orthonormal basis. -/
lemma trace_eq_sum_inner (T : EndHS D) :
    LinearMap.trace ℂ (HS D) T =
      ∑ p : Fin D × Fin D, ⟪EuclideanSpace.basisFun (Fin D × Fin D) ℂ p,
        T (EuclideanSpace.basisFun (Fin D × Fin D) ℂ p)⟫_ℂ := by
  let b := EuclideanSpace.basisFun (Fin D × Fin D) ℂ
  rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis T]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  change (b.repr (T (b p))) p = ⟪b p, T (b p)⟫_ℂ
  rw [b.repr_apply_apply]

/-- Trace of `M * M^*` equals `∑_p ‖M^* e_p‖²` (as a complex number). -/
lemma trace_mul_adjoint (M : EndHS D) :
    LinearMap.trace ℂ (HS D) (M * LinearMap.adjoint M) =
      ∑ p : Fin D × Fin D,
        ((‖LinearMap.adjoint M (EuclideanSpace.basisFun (Fin D × Fin D) ℂ p)‖ ^ 2 : ℝ) : ℂ) := by
  rw [trace_eq_sum_inner]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  change ⟪EuclideanSpace.basisFun (Fin D × Fin D) ℂ p,
    M (LinearMap.adjoint M (EuclideanSpace.basisFun (Fin D × Fin D) ℂ p))⟫_ℂ = _
  rw [← LinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K]
  simp

/-- Sum-of-squares trace inequality: `∑ α, tr(M_α M_α^*)` has real part `≥ 0`, and vanishes iff
every `M_α = 0`. -/
lemma sum_trace_mul_adjoint_nonneg_and_eq_zero {ι : Type*} [Fintype ι] (M : ι → EndHS D) :
    (0 : ℝ) ≤ (∑ α : ι, LinearMap.trace ℂ (HS D) (M α * LinearMap.adjoint (M α))).re ∧
    (∑ α : ι, LinearMap.trace ℂ (HS D) (M α * LinearMap.adjoint (M α)) = 0 →
      ∀ α : ι, M α = 0) := by
  have hre : (∑ α : ι, LinearMap.trace ℂ (HS D) (M α * LinearMap.adjoint (M α))).re =
      ∑ α : ι, ∑ p : Fin D × Fin D,
        ‖LinearMap.adjoint (M α) (EuclideanSpace.basisFun (Fin D × Fin D) ℂ p)‖ ^ 2 := by
    simp_rw [trace_mul_adjoint, Complex.re_sum, Complex.ofReal_re]
  constructor
  · rw [hre]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · intro hzero α
    have hre0 : (∑ β : ι, LinearMap.trace ℂ (HS D) (M β * LinearMap.adjoint (M β))).re = 0 := by
      rw [hzero]; simp
    rw [hre] at hre0
    have hα0 : ∑ p : Fin D × Fin D,
        ‖LinearMap.adjoint (M α) (EuclideanSpace.basisFun (Fin D × Fin D) ℂ p)‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp
        hre0 α (Finset.mem_univ α)
    have hbasis0 : ∀ p : Fin D × Fin D,
        LinearMap.adjoint (M α) (EuclideanSpace.basisFun (Fin D × Fin D) ℂ p) = 0 := by
      intro p
      have hp := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp
        hα0 p (Finset.mem_univ p)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hp)
    have hadj0 : LinearMap.adjoint (M α) = 0 := by
      apply (EuclideanSpace.basisFun (Fin D × Fin D) ℂ).toBasis.ext
      intro p
      simpa using hbasis0 p
    rw [← LinearMap.adjoint_adjoint (M α), hadj0, map_zero]

/-- Core bistochastic subspace-image lemma (applies identically to both `LOp` and `ROp`):
for any family `A : ι → EndHS D` with `∑ α, A α * (A α)^* = 1` and `∑ α, (A α)^* * A α = 1`,
if `∀ α, V.map (A α) ≤ W`, then:
1. `finrank ℂ V ≤ finrank ℂ W`;
2. if `finrank ℂ W = finrank ℂ V`, then `∑ α, A α * P_V * (A α)^* = P_W` and
   `∀ α, A α * P_V = P_W * A α`. -/
lemma bistoch_subspace_step {ι : Type*} [Fintype ι] (A : ι → EndHS D)
    (hUnital : ∑ α : ι, A α * LinearMap.adjoint (A α) = 1)
    (hTP : ∑ α : ι, LinearMap.adjoint (A α) * A α = 1)
    (V W : Submodule ℂ (HS D)) (hmap : ∀ α : ι, V.map (A α) ≤ W) :
    Module.finrank ℂ V ≤ Module.finrank ℂ W ∧
    (Module.finrank ℂ W = Module.finrank ℂ V →
      (∑ α : ι, A α * orthProj V * LinearMap.adjoint (A α) = orthProj W) ∧
      (∀ α : ι, A α * orthProj V = orthProj W * A α)) := by
  let PV : EndHS D := orthProj V
  let PW : EndHS D := orthProj W
  let ΦV : EndHS D := ∑ α : ι, A α * PV * LinearMap.adjoint (A α)
  let M : ι → EndHS D := fun α ↦ PW * A α * (1 - PV)
  have hL : ∀ α : ι, PW * A α * PV = A α * PV := fun α ↦
    orthProj_mul_of_mapsTo (hmap α)
  have hRadj : ∀ α : ι, PV * LinearMap.adjoint (A α) * PW = PV * LinearMap.adjoint (A α) := by
    intro α
    have := congrArg LinearMap.adjoint (hL α)
    simp only [adjoint_mul_end, PV, PW, orthProj_adjoint, mul_assoc] at this
    exact this
  have hPW_ΦV_PW : PW * ΦV * PW = ΦV := by
    simp only [ΦV, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hPVsq : PV * PV = PV := orthProj_mul_self V
    calc PW * (A α * PV * LinearMap.adjoint (A α)) * PW
        = (PW * A α * PV) * (PV * LinearMap.adjoint (A α) * PW) := by
          simp only [mul_assoc]
          congr 2
          rw [← mul_assoc PV PV, hPVsq]
      _ = (A α * PV) * (PV * LinearMap.adjoint (A α)) := by rw [hL α, hRadj α]
      _ = A α * PV * LinearMap.adjoint (A α) := by
          simp only [mul_assoc]
          congr 1
          rw [← mul_assoc PV PV, hPVsq]
  have hM_adj : ∀ α : ι, LinearMap.adjoint (M α) = (1 - PV) * LinearMap.adjoint (A α) * PW := by
    intro α
    simp only [M, adjoint_mul_end, map_sub, LinearMap.adjoint_one, PV, PW, orthProj_adjoint,
      mul_assoc]
  have h1PV_sq : (1 - PV) * (1 - PV) = (1 - PV) := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, PV, orthProj_mul_self]
    abel
  have hSOS : PW - ΦV = ∑ α : ι, M α * LinearMap.adjoint (M α) := by
    have hsum1 : ∑ α : ι, A α * (1 - PV) * LinearMap.adjoint (A α) = 1 - ΦV := by
      simp only [ΦV, mul_sub, sub_mul, mul_one, Finset.sum_sub_distrib, hUnital]
    calc PW - ΦV
        = PW * 1 * PW - PW * ΦV * PW := by
          rw [hPW_ΦV_PW, mul_one, orthProj_mul_self]
      _ = PW * (1 - ΦV) * PW := by
          simp only [mul_sub, sub_mul]
      _ = PW * (∑ α : ι, A α * (1 - PV) * LinearMap.adjoint (A α)) * PW := by rw [hsum1]
      _ = ∑ α : ι, M α * LinearMap.adjoint (M α) := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [hM_adj α]
          simp only [M, mul_assoc]
          congr 2
          rw [← mul_assoc (1 - PV) (1 - PV), h1PV_sq]
  have htr_ΦV : LinearMap.trace ℂ (HS D) ΦV = (Module.finrank ℂ V : ℂ) := by
    simp only [ΦV, map_sum]
    have hc : ∀ α : ι, LinearMap.trace ℂ (HS D) (A α * PV * LinearMap.adjoint (A α)) =
        LinearMap.trace ℂ (HS D) ((LinearMap.adjoint (A α) * A α) * PV) := fun α ↦ by
      rw [trace_mul_comm_end (A α * PV) (LinearMap.adjoint (A α)), ← mul_assoc]
    simp_rw [hc, ← map_sum, ← Finset.sum_mul, hTP, one_mul]
    exact trace_orthProj V
  have htr_diff : ∑ α : ι, LinearMap.trace ℂ (HS D) (M α * LinearMap.adjoint (M α)) =
      (Module.finrank ℂ W : ℂ) - (Module.finrank ℂ V : ℂ) := by
    rw [← map_sum, ← hSOS, map_sub, trace_orthProj W, htr_ΦV]
  obtain ⟨hnonneg, heq0⟩ := sum_trace_mul_adjoint_nonneg_and_eq_zero M
  constructor
  · rw [htr_diff] at hnonneg
    have hreal : (0 : ℝ) ≤ (Module.finrank ℂ W : ℝ) - (Module.finrank ℂ V : ℝ) := by
      simpa using hnonneg
    exact Nat.cast_le.mp (sub_nonneg.mp hreal)
  · intro hdim
    have h0 : ∑ α : ι, LinearMap.trace ℂ (HS D) (M α * LinearMap.adjoint (M α)) = 0 := by
      rw [htr_diff, hdim, sub_self]
    have hM0 : ∀ α : ι, M α = 0 := heq0 h0
    have hΦeq : ΦV = PW := by
      have : PW - ΦV = 0 := by
        rw [hSOS]
        exact Finset.sum_eq_zero fun α _ ↦ by rw [hM0 α, zero_mul]
      exact (sub_eq_zero.mp this).symm
    refine ⟨hΦeq, fun α ↦ ?_⟩
    have h1 : PW * A α - PW * A α * PV = 0 := by
      simpa [M, mul_sub, mul_one, mul_assoc] using hM0 α
    have h2 : PW * A α = PW * A α * PV := sub_eq_zero.mp h1
    rw [h2, hL α]

/-- Self-adjoint idempotent operator equals the orthogonal projection onto its range. -/
lemma eq_orthProj_range_of_selfAdjoint_idemp (Q : EndHS D)
    (hsa : LinearMap.adjoint Q = Q) (hidemp : Q * Q = Q) :
    Q = orthProj (LinearMap.range Q) := by
  refine LinearMap.ext fun x ↦ ?_
  have hmem : Q x ∈ LinearMap.range Q := ⟨x, rfl⟩
  have horth : ∀ w ∈ LinearMap.range Q, ⟪x - Q x, w⟫_ℂ = 0 := by
    rintro _ ⟨y, rfl⟩
    rw [inner_sub_left]
    have h1 : ⟪Q x, Q y⟫_ℂ = ⟪x, Q (Q y)⟫_ℂ := by
      rw [← LinearMap.adjoint_inner_right, hsa]
    have hqy : Q (Q y) = Q y := LinearMap.congr_fun hidemp y
    rw [h1, hqy, sub_self]
  exact (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := LinearMap.range Q)
    (u := x) (v := Q x) hmem horth).symm

/-- The range of `Φ_L(P_V)` equals `⨆ α, V.map (LOp (K α))`. -/
lemma range_PhiL_orthProj {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin D) (Fin D) ℂ)
    (V : Submodule ℂ (HS D)) :
    LinearMap.range (PhiL K (orthProj V)) = ⨆ α : ι, V.map (LOp (K α)) := by
  let Q : EndHS D := PhiL K (orthProj V)
  let W : Submodule ℂ (HS D) := ⨆ α : ι, V.map (LOp (K α))
  have hle : LinearMap.range Q ≤ W := by
    rintro y ⟨x, rfl⟩
    simp only [Q, PhiL, LinearMap.sum_apply, Module.End.mul_apply]
    refine Submodule.sum_mem W fun α _ ↦ ?_
    refine Submodule.mem_iSup_of_mem α ?_
    exact ⟨orthProj V (LinearMap.adjoint (LOp (K α)) x),
      Submodule.starProjection_apply_mem V _, rfl⟩
  have hQsa : LinearMap.adjoint Q = Q := by
    simp only [Q, PhiL, map_sum, adjoint_mul_end, LinearMap.adjoint_adjoint,
      orthProj_adjoint, mul_assoc]
  have horth : (LinearMap.range Q)ᗮ ≤ Wᗮ := by
    intro y hy
    have hQy : Q y = 0 := by
      rw [LinearMap.orthogonal_range, hQsa] at hy
      exact hy
    have hself : ⟪y, Q y⟫_ℂ = 0 := by rw [hQy, inner_zero_right]
    have hsum : ⟪y, Q y⟫_ℂ =
        ∑ α : ι, ((‖orthProj V (LinearMap.adjoint (LOp (K α)) y)‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Q, PhiL, LinearMap.sum_apply, inner_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      change ⟪y, LOp (K α) (orthProj V (LinearMap.adjoint (LOp (K α)) y))⟫_ℂ = _
      rw [← LinearMap.adjoint_inner_left]
      have hsq : orthProj V (orthProj V (LinearMap.adjoint (LOp (K α)) y)) =
          orthProj V (LinearMap.adjoint (LOp (K α)) y) :=
        LinearMap.congr_fun (orthProj_mul_self V) _
      calc ⟪LinearMap.adjoint (LOp (K α)) y, orthProj V (LinearMap.adjoint (LOp (K α)) y)⟫_ℂ
          = ⟪LinearMap.adjoint (LOp (K α)) y,
              orthProj V (orthProj V (LinearMap.adjoint (LOp (K α)) y))⟫_ℂ := by rw [hsq]
        _ = ⟪orthProj V (LinearMap.adjoint (LOp (K α)) y),
              orthProj V (LinearMap.adjoint (LOp (K α)) y)⟫_ℂ := by
            rw [← LinearMap.adjoint_inner_left, orthProj_adjoint]
        _ = _ := by rw [inner_self_eq_norm_sq_to_K]; simp
    rw [hsum] at hself
    have hre0 : ∑ α : ι, ‖orthProj V (LinearMap.adjoint (LOp (K α)) y)‖ ^ 2 = 0 := by
      have := congrArg Complex.re hself
      simpa [Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re] using this
    have hall : ∀ α : ι, orthProj V (LinearMap.adjoint (LOp (K α)) y) = 0 := fun α ↦ by
      have hα := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp
        hre0 α (Finset.mem_univ α)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hα)
    rw [Submodule.mem_orthogonal']
    intro w hw
    induction hw using Submodule.iSup_induction' with
    | mem α z hz =>
      rcases hz with ⟨v, hv, rfl⟩
      rw [← LinearMap.adjoint_inner_left]
      have hv_eq : orthProj V v = v := V.starProjection_eq_self_iff.mpr hv
      calc ⟪LinearMap.adjoint (LOp (K α)) y, v⟫_ℂ
          = ⟪LinearMap.adjoint (LOp (K α)) y, orthProj V v⟫_ℂ := by rw [hv_eq]
        _ = ⟪orthProj V (LinearMap.adjoint (LOp (K α)) y), v⟫_ℂ := by
            rw [← LinearMap.adjoint_inner_left, orthProj_adjoint]
        _ = 0 := by rw [hall α, inner_zero_left]
    | zero => simp
    | add _ _ _ _ ih1 ih2 => rw [inner_add_right, ih1, ih2, add_zero]
  have hge : W ≤ LinearMap.range Q := by
    have := Submodule.orthogonal_le horth
    simpa [Submodule.orthogonal_orthogonal] using this
  exact le_antisymm hle hge

/-- Transport `krausSpanPow K k` to a submodule of `HS D`. -/
noncomputable def spanHS {ι : Type*} (K : ι → Matrix (Fin D) (Fin D) ℂ) (k : ℕ) :
    Submodule ℂ (HS D) :=
  (krausSpanPow K k).map toHS.toLinearMap

lemma finrank_spanHS {ι : Type*} (K : ι → Matrix (Fin D) (Fin D) ℂ) (k : ℕ) :
    Module.finrank ℂ (spanHS K k) = Module.finrank ℂ (krausSpanPow K k) :=
  LinearEquiv.finrank_map_eq toHS (krausSpanPow K k)

lemma spanHS_succ_left {ι : Type*} (K : ι → Matrix (Fin D) (Fin D) ℂ) (k : ℕ) :
    spanHS K (k + 1) = ⨆ α : ι, (spanHS K k).map (LOp (K α)) := by
  simp only [spanHS, krausSpanPow, Submodule.map_iSup]
  refine iSup_congr fun α ↦ ?_
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  rfl

lemma spanHS_succ_right {ι : Type*} (K : ι → Matrix (Fin D) (Fin D) ℂ) (k : ℕ) :
    spanHS K (k + 1) = ⨆ β : ι, (spanHS K k).map (ROp (K β)) := by
  simp only [spanHS, krausSpanPow_succ_eq_right K k, Submodule.map_iSup]
  refine iSup_congr fun β ↦ ?_
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  rfl

/-- **Theorem A1 (Part 1 — Monotonicity):** For every bistochastic Kraus family `K` and every `k`,
`finrank ℂ (S^k) ≤ finrank ℂ (S^(k+1))`. -/
theorem krausSpanPow_finrank_mono {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin D) (Fin D) ℂ)
    (hTP : ∑ α : ι, (K α)ᴴ * K α = 1)
    (hUnital : ∑ α : ι, K α * (K α)ᴴ = 1) (k : ℕ) :
    Module.finrank ℂ (krausSpanPow K k) ≤ Module.finrank ℂ (krausSpanPow K (k + 1)) := by
  rw [← finrank_spanHS K k, ← finrank_spanHS K (k + 1)]
  refine (bistoch_subspace_step (fun α ↦ LOp (K α))
    (sum_LOp_mul_adj K hUnital) (sum_adj_mul_LOp K hTP)
    (spanHS K k) (spanHS K (k + 1)) ?_).1
  intro α
  rw [spanHS_succ_left]
  exact le_iSup (fun β ↦ (spanHS K k).map (LOp (K β))) α

/-- **Core 6-Line Propagation Step (Zero Wedderburn–Artin):** If `finrank (S^(k+1)) = finrank (S^k)`
for a bistochastic Kraus family, then `finrank (S^(k+2)) = finrank (S^(k+1))`. -/
theorem krausSpanPow_plateau_step {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin D) (Fin D) ℂ)
    (hTP : ∑ α : ι, (K α)ᴴ * K α = 1)
    (hUnital : ∑ α : ι, K α * (K α)ᴴ = 1) (k : ℕ)
    (hdim : Module.finrank ℂ (krausSpanPow K (k + 1)) = Module.finrank ℂ (krausSpanPow K k)) :
    Module.finrank ℂ (krausSpanPow K (k + 2)) = Module.finrank ℂ (krausSpanPow K (k + 1)) := by
  rw [← finrank_spanHS K k, ← finrank_spanHS K (k + 1)] at hdim
  rw [← finrank_spanHS K (k + 2), ← finrank_spanHS K (k + 1)]
  have hL := (bistoch_subspace_step (fun α ↦ LOp (K α))
    (sum_LOp_mul_adj K hUnital) (sum_adj_mul_LOp K hTP)
    (spanHS K k) (spanHS K (k + 1)) (fun α ↦ by
      rw [spanHS_succ_left]; exact le_iSup (fun β ↦ (spanHS K k).map (LOp (K β))) α)).2 hdim
  have hR := (bistoch_subspace_step (fun β ↦ ROp (K β))
    (sum_ROp_mul_adj K hTP) (sum_adj_mul_ROp K hUnital)
    (spanHS K k) (spanHS K (k + 1)) (fun β ↦ by
      rw [spanHS_succ_right]; exact le_iSup (fun γ ↦ (spanHS K k).map (ROp (K γ))) β)).2 hdim
  obtain ⟨_, hL_int⟩ := hL
  obtain ⟨hR_eq, _⟩ := hR
  -- Step 1: L_{K_α} * P_{k+1} = Φ_R(P_{k+1}) * L_{K_α} for every α!
  have h_comm : ∀ α : ι, LOp (K α) * orthProj (spanHS K (k + 1)) =
      PhiR K (orthProj (spanHS K (k + 1))) * LOp (K α) := by
    intro α
    calc LOp (K α) * orthProj (spanHS K (k + 1))
        = LOp (K α) * PhiR K (orthProj (spanHS K k)) := by rw [← hR_eq]; rfl
      _ = ∑ β : ι, LOp (K α) * (ROp (K β) * orthProj (spanHS K k) *
            LinearMap.adjoint (ROp (K β))) := by
          simp only [PhiR, Finset.mul_sum]
      _ = ∑ β : ι, ROp (K β) * (LOp (K α) * orthProj (spanHS K k)) *
            LinearMap.adjoint (ROp (K β)) := by
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          simp only [← mul_assoc]
          rw [LOp_mul_ROp]
      _ = ∑ β : ι, ROp (K β) * (orthProj (spanHS K (k + 1)) * LOp (K α)) *
            LinearMap.adjoint (ROp (K β)) := by
          refine Finset.sum_congr rfl fun β _ ↦ by rw [hL_int α]
      _ = ∑ β : ι, (ROp (K β) * orthProj (spanHS K (k + 1)) *
            LinearMap.adjoint (ROp (K β))) * LOp (K α) := by
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          simp only [mul_assoc]
          congr 2
          rw [ROp_adjoint, LOp_mul_ROp]
      _ = PhiR K (orthProj (spanHS K (k + 1))) * LOp (K α) := by
          simp only [PhiR, Finset.sum_mul]
  -- Step 2: Φ_L(P_{k+1}) = Φ_R(P_{k+1})!
  have hLR : PhiL K (orthProj (spanHS K (k + 1))) = PhiR K (orthProj (spanHS K (k + 1))) := by
    calc PhiL K (orthProj (spanHS K (k + 1)))
        = ∑ α : ι, (LOp (K α) * orthProj (spanHS K (k + 1))) *
            LinearMap.adjoint (LOp (K α)) := rfl
      _ = ∑ α : ι, (PhiR K (orthProj (spanHS K (k + 1))) * LOp (K α)) *
            LinearMap.adjoint (LOp (K α)) := by
          refine Finset.sum_congr rfl fun α _ ↦ by rw [h_comm α]
      _ = PhiR K (orthProj (spanHS K (k + 1))) *
            (∑ α : ι, LOp (K α) * LinearMap.adjoint (LOp (K α))) := by
          simp only [Finset.mul_sum, mul_assoc]
      _ = PhiR K (orthProj (spanHS K (k + 1))) := by
          rw [sum_LOp_mul_adj K hUnital, mul_one]
  -- Step 3: Q := Φ_L(P_{k+1}) is idempotent and self-adjoint!
  let Q : EndHS D := PhiL K (orthProj (spanHS K (k + 1)))
  have hQ_idemp : Q * Q = Q := by
    have hQeq : Q = Q * Q :=
      calc Q
          = ∑ α : ι, LOp (K α) * (orthProj (spanHS K (k + 1)) * orthProj (spanHS K (k + 1))) *
              LinearMap.adjoint (LOp (K α)) := by
            simp only [Q, PhiL, orthProj_mul_self]
        _ = ∑ α : ι, (LOp (K α) * orthProj (spanHS K (k + 1))) *
              (orthProj (spanHS K (k + 1)) * LinearMap.adjoint (LOp (K α))) := by
            simp only [mul_assoc]
        _ = ∑ α : ι, (PhiR K (orthProj (spanHS K (k + 1))) * LOp (K α)) *
              (orthProj (spanHS K (k + 1)) * LinearMap.adjoint (LOp (K α))) := by
            refine Finset.sum_congr rfl fun α _ ↦ by rw [h_comm α]
        _ = PhiR K (orthProj (spanHS K (k + 1))) * Q := by
            simp only [Q, PhiL, Finset.mul_sum, mul_assoc]
        _ = Q * Q := by rw [← hLR]
    exact hQeq.symm
  have hQ_sa : LinearMap.adjoint Q = Q := by
    simp only [Q, PhiL, map_sum, adjoint_mul_end, LinearMap.adjoint_adjoint,
      orthProj_adjoint, mul_assoc]
  -- Step 4: Q = P_{k+2}, so taking traces gives finrank (S^(k+2)) = finrank (S^(k+1))!
  have hQ_eq : Q = orthProj (spanHS K (k + 2)) := by
    have hr : LinearMap.range Q = spanHS K (k + 2) := by
      rw [range_PhiL_orthProj, ← spanHS_succ_left]
    rw [← hr]
    exact eq_orthProj_range_of_selfAdjoint_idemp Q hQ_sa hQ_idemp
  have htr : (Module.finrank ℂ (spanHS K (k + 2)) : ℂ) =
      (Module.finrank ℂ (spanHS K (k + 1)) : ℂ) := by
    calc (Module.finrank ℂ (spanHS K (k + 2)) : ℂ)
        = LinearMap.trace ℂ (HS D) (orthProj (spanHS K (k + 2))) := (trace_orthProj _).symm
      _ = LinearMap.trace ℂ (HS D) Q := by rw [← hQ_eq]
      _ = LinearMap.trace ℂ (HS D) (orthProj (spanHS K (k + 1))) := trace_PhiL K hTP _
      _ = (Module.finrank ℂ (spanHS K (k + 1)) : ℂ) := trace_orthProj _
  exact Nat.cast_injective htr

/-- **Theorem A1 (Part 2 — Plateau Permanence):** Once `finrank (S^(k+1)) = finrank (S^k)`,
the dimension remains constant `finrank (S^(k+m)) = finrank (S^k)` for every `m : ℕ`. -/
theorem krausSpanPow_plateau_forever {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin D) (Fin D) ℂ)
    (hTP : ∑ α : ι, (K α)ᴴ * K α = 1)
    (hUnital : ∑ α : ι, K α * (K α)ᴴ = 1) (k : ℕ)
    (hdim : Module.finrank ℂ (krausSpanPow K (k + 1)) = Module.finrank ℂ (krausSpanPow K k)) :
    ∀ m : ℕ, Module.finrank ℂ (krausSpanPow K (k + m)) = Module.finrank ℂ (krausSpanPow K k)
  | 0 => rfl
  | 1 => hdim
  | m + 2 => by
    have ihm : Module.finrank ℂ (krausSpanPow K (k + m)) = Module.finrank ℂ (krausSpanPow K k) :=
      krausSpanPow_plateau_forever K hTP hUnital k hdim m
    have ihm1 : Module.finrank ℂ (krausSpanPow K (k + m + 1)) =
        Module.finrank ℂ (krausSpanPow K k) := by
      rw [show k + m + 1 = k + (m + 1) by omega]
      exact krausSpanPow_plateau_forever K hTP hUnital k hdim (m + 1)
    have hstep : Module.finrank ℂ (krausSpanPow K (k + m + 1)) =
        Module.finrank ℂ (krausSpanPow K (k + m)) := by
      rw [ihm1, ihm]
    have h2 := krausSpanPow_plateau_step K hTP hUnital (k + m) hstep
    rw [show k + (m + 2) = (k + m) + 2 by omega, h2, ihm1]

lemma finrank_matrix_eq_sq :
    Module.finrank ℂ (Matrix (Fin D) (Fin D) ℂ) = D * D := by
  rw [LinearEquiv.finrank_eq (toHS (D := D))]
  simp [HS, Fintype.card_prod]

/-- **Theorem A1 (Part 3 — Strict Growth Before Full Span):** For every eventually injective
bistochastic Kraus family (`∃ N, S^N = ⊤`), `S^k ≠ ⊤ → finrank (S^k) < finrank (S^(k+1))`. -/
theorem theoremA1_bistochastic_strict_growth {ι : Type*} [Fintype ι]
    (K : ι → Matrix (Fin D) (Fin D) ℂ)
    (hTP : ∑ α : ι, (K α)ᴴ * K α = 1)
    (hUnital : ∑ α : ι, K α * (K α)ᴴ = 1)
    (hInj : ∃ N : ℕ, krausSpanPow K N = ⊤) (k : ℕ)
    (hne : krausSpanPow K k ≠ ⊤) :
    Module.finrank ℂ (krausSpanPow K k) < Module.finrank ℂ (krausSpanPow K (k + 1)) := by
  have hle := krausSpanPow_finrank_mono K hTP hUnital k
  refine lt_of_le_of_ne hle fun heq ↦ hne ?_
  rcases hInj with ⟨N, hN⟩
  have hmono_all : ∀ a b : ℕ, a ≤ b →
      Module.finrank ℂ (krausSpanPow K a) ≤ Module.finrank ℂ (krausSpanPow K b) := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d with
    | zero => exact le_rfl
    | succ d ih => exact le_trans ih (krausSpanPow_finrank_mono K hTP hUnital (a + d))
  have hfull : Module.finrank ℂ (krausSpanPow K k) =
      Module.finrank ℂ (Matrix (Fin D) (Fin D) ℂ) := by
    have h1 : Module.finrank ℂ (krausSpanPow K k) ≤ Module.finrank ℂ (Matrix (Fin D) (Fin D) ℂ) :=
      Submodule.finrank_le _
    have h2 : Module.finrank ℂ (Matrix (Fin D) (Fin D) ℂ) ≤ Module.finrank ℂ (krausSpanPow K k) := by
      have hNdim : Module.finrank ℂ (krausSpanPow K N) =
          Module.finrank ℂ (Matrix (Fin D) (Fin D) ℂ) := by
        rw [hN]; exact finrank_top ℂ _
      rw [← hNdim]
      by_cases hkn : k ≤ N
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkn
        rw [krausSpanPow_plateau_forever K hTP hUnital k heq.symm m]
      · exact hmono_all N k (le_of_not_ge hkn)
    exact le_antisymm h1 h2
  exact Submodule.eq_top_of_finrank_eq hfull

/-- **Theorem A1 (Main Headline — Unconditional All-$D$ Bistochastic Quantum Wielandt Bound):**
For every abstract dimension `D : ℕ` and every eventually injective bistochastic Kraus system
`K : ι → Matrix (Fin D) (Fin D) ℂ` (arbitrary Kraus rank, arbitrary multiplicities, allowing
completely singular Kraus spans):
1. `krausSpanPow K (D * D - finrank ℂ (krausSpanPow K 1) + 1) = ⊤`;
2. if `2 ≤ finrank ℂ (krausSpanPow K 1)`, then `krausSpanPow K (D * D - 1) = ⊤`. -/
theorem theoremA1_bistochastic_wielandt_bound {ι : Type*} [Fintype ι]
    (K : ι → Matrix (Fin D) (Fin D) ℂ)
    (hTP : ∑ α : ι, (K α)ᴴ * K α = 1)
    (hUnital : ∑ α : ι, K α * (K α)ᴴ = 1)
    (hInj : ∃ N : ℕ, krausSpanPow K N = ⊤) :
    krausSpanPow K (D * D - Module.finrank ℂ (krausSpanPow K 1) + 1) = ⊤ ∧
    (2 ≤ Module.finrank ℂ (krausSpanPow K 1) → krausSpanPow K (D * D - 1) = ⊤) := by
  have hstep_grow : ∀ m : ℕ, krausSpanPow K (1 + m) ≠ ⊤ →
      Module.finrank ℂ (krausSpanPow K 1) + m ≤ Module.finrank ℂ (krausSpanPow K (1 + m)) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hne
      have hne_prev : krausSpanPow K (1 + m) ≠ ⊤ := by
        intro htop
        have hle := krausSpanPow_finrank_mono K hTP hUnital (1 + m)
        rw [htop, finrank_top] at hle
        rw [show 1 + (m + 1) = (1 + m) + 1 by omega] at hne
        exact hne (Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) hle))
      have hlt := theoremA1_bistochastic_strict_growth K hTP hUnital hInj (1 + m) hne_prev
      have hprev := ih hne_prev
      rw [show 1 + (m + 1) = (1 + m) + 1 by omega]
      omega
  have h1le : Module.finrank ℂ (krausSpanPow K 1) ≤ D * D := by
    rw [← finrank_matrix_eq_sq (D := D)]
    exact Submodule.finrank_le _
  have hmain : krausSpanPow K (D * D - Module.finrank ℂ (krausSpanPow K 1) + 1) = ⊤ := by
    by_contra hne
    have hidx : D * D - Module.finrank ℂ (krausSpanPow K 1) + 1 =
        1 + (D * D - Module.finrank ℂ (krausSpanPow K 1)) := by omega
    rw [hidx] at hne
    have hge := hstep_grow (D * D - Module.finrank ℂ (krausSpanPow K 1)) hne
    have hfull : Module.finrank ℂ
        (krausSpanPow K (1 + (D * D - Module.finrank ℂ (krausSpanPow K 1)))) =
        Module.finrank ℂ (Matrix (Fin D) (Fin D) ℂ) := by
      have hle := Submodule.finrank_le
        (krausSpanPow K (1 + (D * D - Module.finrank ℂ (krausSpanPow K 1))))
      rw [finrank_matrix_eq_sq] at hle ⊢
      omega
    exact hne (Submodule.eq_top_of_finrank_eq hfull)
  refine ⟨hmain, fun h2 ↦ ?_⟩
  have hle_idx : D * D - Module.finrank ℂ (krausSpanPow K 1) + 1 ≤ D * D - 1 := by omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle_idx
  rw [hd]
  have hstay : ∀ t : ℕ,
      krausSpanPow K (D * D - Module.finrank ℂ (krausSpanPow K 1) + 1 + t) = ⊤ := by
    intro t
    induction t with
    | zero => simpa using hmain
    | succ t ih =>
      have hmono := krausSpanPow_finrank_mono K hTP hUnital
        (D * D - Module.finrank ℂ (krausSpanPow K 1) + 1 + t)
      rw [ih, finrank_top] at hmono
      exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) hmono)
  exact hstay d

end BistochasticWielandt
