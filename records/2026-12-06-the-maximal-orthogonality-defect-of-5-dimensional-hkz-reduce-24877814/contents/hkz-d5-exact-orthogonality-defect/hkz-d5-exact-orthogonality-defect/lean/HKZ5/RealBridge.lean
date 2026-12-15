import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.LinearAlgebra.Matrix.Block
import HKZ5.KernelCheck

/-!
# Real Euclidean Bridge for 5D HKZ-Reduced Bases

This module defines textbook HKZ-reducedness (`IsHKZReduced`) and squared orthogonality defect
(`sqOrthogonalityDefect`) for any basis `b : Fin n → EuclideanSpace ℝ (Fin n)` using Mathlib's
`InnerProductSpace.gramSchmidt`, orthogonal projection `Submodule.starProjection`, Gram matrix
determinant, and `ZLattice.covolume`.

It then constructs the explicit basis `witnessBasis w dR : Fin 5 → EuclideanSpace ℝ (Fin 5)` for
any cleared-denominator integer witness `(w : IntWitness, dR : Int)` with `0 < dR` and
`checkHKZ w = true`, proving:
1. `witnessBasis_linearIndependent` (and `witnessBasisEquiv : Module.Basis (Fin 5) ℝ _`),
2. `witnessBasis_gramSchmidt`: `gramSchmidt ℝ b i = √(r i) • e i`,
3. `witnessBasis_projOrtho_ofLp`: `(π_k v).ofLp m = if k ≤ m then v.ofLp m else 0`,
4. `witnessBasis_isHKZReduced`: full textbook HKZ-reducedness bridged from `HKZ5.checkHKZ_sound`,
5. Determinant & covolume identities:
   `(gramMatrix b).det = (basisMatrix b).det ^ 2 = (ZLattice.covolume L) ^ 2 = ∏ i, ‖b*_i‖²`.
-/

namespace HKZ5

open scoped RealInnerProductSpace
open Finset Submodule Module

/-! ### Textbook HKZ Definitions in `EuclideanSpace ℝ (Fin n)` -/

/-- Orthogonal projection `π_k` onto `(span ℝ {b 0, ..., b (k - 1)})ᗮ`. -/
noncomputable def projOrtho {n : ℕ} (b : Fin n → EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (Submodule.span ℝ (b '' Set.Iio k))ᗮ.starProjection

/-- Gram-Schmidt coefficient `μ_{i,j} = ⟪b i, b*_j⟫ / ‖b*_j‖²`. -/
noncomputable def gsoCoeff {n : ℕ} (b : Fin n → EuclideanSpace ℝ (Fin n)) (i j : Fin n) : ℝ :=
  inner ℝ (b i) (InnerProductSpace.gramSchmidt ℝ b j) /
    ‖InnerProductSpace.gramSchmidt ℝ b j‖ ^ 2

/-- Textbook **HKZ-reducedness** (Hermite–Korkine–Zolotarev reduction) for a basis
`b : Fin n → EuclideanSpace ℝ (Fin n)`:
1. `b` is `ℝ`-linearly independent,
2. Size-reduced: `|μ_{i,j}| ≤ 1/2` for all `j < i`,
3. Projected-SVP minimality: for every `k : Fin n` and every lattice vector
   `v = ∑ i, x_i • b_i` (`x : Fin n → ℤ`) with `π_k(v) ≠ 0`, `‖b*_k‖² ≤ ‖π_k(v)‖²`. -/
structure IsHKZReduced {n : ℕ} (b : Fin n → EuclideanSpace ℝ (Fin n)) : Prop where
  linearIndependent : LinearIndependent ℝ b
  sizeReduced : ∀ i j : Fin n, j < i → |gsoCoeff b i j| ≤ 1 / 2
  projectedSVP : ∀ (k : Fin n) (x : Fin n → ℤ),
    projOrtho b k (∑ i : Fin n, (x i : ℝ) • b i) ≠ 0 →
    ‖InnerProductSpace.gramSchmidt ℝ b k‖ ^ 2 ≤
      ‖projOrtho b k (∑ i : Fin n, (x i : ℝ) • b i)‖ ^ 2

/-- Squared orthogonality defect `Δ(b) = (∏ i, ‖b_i‖²) / (∏ i, ‖b*_i‖²)`. -/
noncomputable def sqOrthogonalityDefect {n : ℕ} (b : Fin n → EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∏ i : Fin n, ‖b i‖ ^ 2) / (∏ i : Fin n, ‖InnerProductSpace.gramSchmidt ℝ b i‖ ^ 2)

/-- Gram matrix `G_{i,j} = ⟪b_i, b_j⟫`. -/
noncomputable def gramMatrix {n : ℕ} (b : Fin n → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ inner ℝ (b i) (b j)

/-- Row-basis matrix `B_{i,j} = (b_i)_j` in the standard orthonormal basis. -/
noncomputable def basisMatrix {n : ℕ} (b : Fin n → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (b i).ofLp j

theorem gramMatrix_eq_mul_transpose {n : ℕ} (b : Fin n → EuclideanSpace ℝ (Fin n)) :
    gramMatrix b = basisMatrix b * (basisMatrix b).transpose := by
  ext i j
  simp only [gramMatrix, basisMatrix, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
  refine Finset.sum_congr rfl fun m _ ↦ mul_comm _ _

theorem det_gramMatrix_eq_sq_det_basisMatrix {n : ℕ} (b : Fin n → EuclideanSpace ℝ (Fin n)) :
    (gramMatrix b).det = (basisMatrix b).det ^ 2 := by
  rw [gramMatrix_eq_mul_transpose, Matrix.det_mul, Matrix.det_transpose, sq]

/-! ### Explicit Real Basis from a Cleared-Denominator `IntWitness` -/

/-- Rational GSO squared norms `r_m = R_m / dR` as real numbers. -/
noncomputable def rReal (w : IntWitness) (dR : Int) (m : Fin 5) : ℝ :=
  (w.R m : ℝ) / (dR : ℝ)

/-- Rational lower-triangular GSO coefficients `μ_{i,j} = U_{i,j} / dMu` as real numbers. -/
noncomputable def muReal (w : IntWitness) (i j : Fin 5) : ℝ :=
  (w.U i j : ℝ) / (w.dMu : ℝ)

/-- Standard orthonormal basis vector `e_j` in `EuclideanSpace ℝ (Fin 5)`. -/
noncomputable def stdBasisVec (j : Fin 5) : EuclideanSpace ℝ (Fin 5) :=
  EuclideanSpace.basisFun (Fin 5) ℝ j

/-- Explicit basis vectors `b_i = √(r_i) e_i + ∑_{j < i} μ_{i,j} √(r_j) e_j`
constructed directly in coordinates of `EuclideanSpace ℝ (Fin 5)`. -/
noncomputable def witnessBasis (w : IntWitness) (dR : Int) (i : Fin 5) :
    EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 (fun j : Fin 5 ↦ muReal w i j * Real.sqrt (rReal w dR j))

lemma rReal_pos {w : IntWitness} {dR : Int} (hdR : 0 < dR) (hR : ∀ m : Fin 5, 0 < w.R m)
    (m : Fin 5) : 0 < rReal w dR m := by
  unfold rReal
  have h1 : (0 : ℝ) < (w.R m : ℝ) := Int.cast_pos.mpr (hR m)
  have h2 : (0 : ℝ) < (dR : ℝ) := Int.cast_pos.mpr hdR
  exact div_pos h1 h2

lemma rReal_nonneg {w : IntWitness} {dR : Int} (hdR : 0 < dR) (hR : ∀ m : Fin 5, 0 < w.R m)
    (m : Fin 5) : 0 ≤ rReal w dR m :=
  le_of_lt (rReal_pos hdR hR m)

lemma U_self (w : IntWitness) (i : Fin 5) : w.U i i = w.dMu := by
  fin_cases i <;> rfl

lemma U_eq_zero_of_lt (w : IntWitness) {i j : Fin 5} (hij : i < j) : w.U i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [IntWitness.U]

lemma muReal_self {w : IntWitness} (hd : w.dMu ≠ 0) (i : Fin 5) : muReal w i i = 1 := by
  unfold muReal
  rw [U_self]
  exact div_self (Int.cast_ne_zero.mpr hd)

lemma muReal_eq_zero_of_lt (w : IntWitness) {i j : Fin 5} (hij : i < j) : muReal w i j = 0 := by
  unfold muReal
  rw [U_eq_zero_of_lt w hij]
  simp

@[simp]
lemma witnessBasis_ofLp (w : IntWitness) (dR : Int) (i j : Fin 5) :
    (witnessBasis w dR i).ofLp j = muReal w i j * Real.sqrt (rReal w dR j) :=
  rfl

lemma witnessBasis_ofLp_self {w : IntWitness} (dR : Int) (hd : w.dMu ≠ 0) (i : Fin 5) :
    (witnessBasis w dR i).ofLp i = Real.sqrt (rReal w dR i) := by
  rw [witnessBasis_ofLp, muReal_self hd, one_mul]

lemma witnessBasis_ofLp_gt (w : IntWitness) (dR : Int) {i j : Fin 5} (hij : i < j) :
    (witnessBasis w dR i).ofLp j = 0 := by
  rw [witnessBasis_ofLp, muReal_eq_zero_of_lt w hij, zero_mul]

lemma stdBasisVec_ofLp (j m : Fin 5) :
    (stdBasisVec j).ofLp m = if m = j then 1 else 0 := by
  unfold stdBasisVec
  rw [EuclideanSpace.basisFun_apply]
  exact PiLp.single_apply 2 ℝ j 1 m

private lemma ofLp_sum_apply {ι : Type*} (s : Finset ι) (f : ι → EuclideanSpace ℝ (Fin 5))
    (m : Fin 5) : (∑ i ∈ s, f i).ofLp m = ∑ i ∈ s, (f i).ofLp m := by
  rw [WithLp.ofLp_sum, Finset.sum_apply]

lemma witnessBasis_eq_sum {w : IntWitness} (dR : Int) (hd : w.dMu ≠ 0) (i : Fin 5) :
    witnessBasis w dR i =
      Real.sqrt (rReal w dR i) • stdBasisVec i +
        ∑ j ∈ Finset.Iio i, (muReal w i j * Real.sqrt (rReal w dR j)) • stdBasisVec j := by
  ext m
  simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    ofLp_sum_apply, stdBasisVec_ofLp, mul_ite, mul_one, mul_zero]
  by_cases hmi : m = i
  · subst hmi
    rw [witnessBasis_ofLp_self dR hd, Finset.sum_eq_zero]
    · simp
    · intro j hj
      have hjm : m ≠ j := ne_of_gt (Finset.mem_Iio.mp hj)
      simp [hjm]
  · simp only [hmi, ↓reduceIte, zero_add]
    by_cases hlt : m < i
    · rw [Finset.sum_eq_single m]
      · simp [witnessBasis_ofLp]
      · intro j _ hjm; simp [Ne.symm hjm]
      · intro hm; exact absurd (Finset.mem_Iio.mpr hlt) hm
    · have him : i < m := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hmi)
      rw [witnessBasis_ofLp_gt w dR him, Finset.sum_eq_zero]
      intro j hj
      have hjm : m ≠ j := ne_of_gt ((Finset.mem_Iio.mp hj).trans him)
      simp [hjm]

/-! ### Linear Independence and Exact Gram-Schmidt Orthogonalization -/

theorem witnessBasis_linearIndependent {w : IntWitness} {dR : Int}
    (hd : 0 < w.dMu) (hdR : 0 < dR) (hR : ∀ m : Fin 5, 0 < w.R m) :
    LinearIndependent ℝ (witnessBasis w dR) := by
  have hdne : w.dMu ≠ 0 := ne_of_gt hd
  have hsqrt_ne : ∀ m : Fin 5, Real.sqrt (rReal w dR m) ≠ 0 := fun m ↦
    ne_of_gt (Real.sqrt_pos.mpr (rReal_pos hdR hR m))
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hcoord : ∀ m : Fin 5, ∑ i : Fin 5, c i * (witnessBasis w dR i).ofLp m = 0 := by
    intro m
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v.ofLp m) hc
    simpa [ofLp_sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] using h
  have hc4 : c 4 = 0 := by
    have h := hcoord 4
    rw [Fin.sum_univ_five] at h
    simp only [witnessBasis_ofLp_gt w dR (by decide : (0 : Fin 5) < 4),
      witnessBasis_ofLp_gt w dR (by decide : (1 : Fin 5) < 4),
      witnessBasis_ofLp_gt w dR (by decide : (2 : Fin 5) < 4),
      witnessBasis_ofLp_gt w dR (by decide : (3 : Fin 5) < 4),
      witnessBasis_ofLp_self dR hdne 4, mul_zero, zero_add] at h
    exact (mul_eq_zero.mp h).resolve_right (hsqrt_ne 4)
  have hc3 : c 3 = 0 := by
    have h := hcoord 3
    rw [Fin.sum_univ_five] at h
    simp only [witnessBasis_ofLp_gt w dR (by decide : (0 : Fin 5) < 3),
      witnessBasis_ofLp_gt w dR (by decide : (1 : Fin 5) < 3),
      witnessBasis_ofLp_gt w dR (by decide : (2 : Fin 5) < 3),
      witnessBasis_ofLp_self dR hdne 3, hc4, mul_zero, zero_mul, zero_add, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_right (hsqrt_ne 3)
  have hc2 : c 2 = 0 := by
    have h := hcoord 2
    rw [Fin.sum_univ_five] at h
    simp only [witnessBasis_ofLp_gt w dR (by decide : (0 : Fin 5) < 2),
      witnessBasis_ofLp_gt w dR (by decide : (1 : Fin 5) < 2),
      witnessBasis_ofLp_self dR hdne 2, hc3, hc4, mul_zero, zero_mul, zero_add, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_right (hsqrt_ne 2)
  have hc1 : c 1 = 0 := by
    have h := hcoord 1
    rw [Fin.sum_univ_five] at h
    simp only [witnessBasis_ofLp_gt w dR (by decide : (0 : Fin 5) < 1),
      witnessBasis_ofLp_self dR hdne 1, hc2, hc3, hc4, mul_zero, zero_mul, zero_add, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_right (hsqrt_ne 1)
  have hc0 : c 0 = 0 := by
    have h := hcoord 0
    rw [Fin.sum_univ_five] at h
    simp only [witnessBasis_ofLp_self dR hdne 0, hc1, hc2, hc3, hc4,
      zero_mul, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_right (hsqrt_ne 0)
  intro i
  fin_cases i <;> assumption

/-- `witnessBasis w dR` promoted to a `Module.Basis (Fin 5) ℝ (EuclideanSpace ℝ (Fin 5))`. -/
noncomputable def witnessModuleBasis {w : IntWitness} {dR : Int}
    (hd : 0 < w.dMu) (hdR : 0 < dR) (hR : ∀ m : Fin 5, 0 < w.R m) :
    Module.Basis (Fin 5) ℝ (EuclideanSpace ℝ (Fin 5)) :=
  basisOfLinearIndependentOfCardEqFinrank
    (witnessBasis_linearIndependent hd hdR hR)
    (by simp)

@[simp]
lemma coe_witnessModuleBasis {w : IntWitness} {dR : Int}
    (hd : 0 < w.dMu) (hdR : 0 < dR) (hR : ∀ m : Fin 5, 0 < w.R m) :
    ⇑(witnessModuleBasis hd hdR hR) = witnessBasis w dR := by
  ext i j
  simp [witnessModuleBasis]

/-- Exact Gram-Schmidt orthogonalization: `gramSchmidt ℝ (witnessBasis w dR) i = √(r_i) • e_i`. -/
theorem witnessBasis_gramSchmidt {w : IntWitness} {dR : Int}
    (hd : 0 < w.dMu) (hdR : 0 < dR) (hR : ∀ m : Fin 5, 0 < w.R m) (i : Fin 5) :
    InnerProductSpace.gramSchmidt ℝ (witnessBasis w dR) i =
      Real.sqrt (rReal w dR i) • stdBasisVec i := by
  have hdne : w.dMu ≠ 0 := ne_of_gt hd
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rw [InnerProductSpace.gramSchmidt_def]
    have hsum : ∑ j ∈ Finset.Iio i,
        (ℝ ∙ InnerProductSpace.gramSchmidt ℝ (witnessBasis w dR) j).starProjection
          (witnessBasis w dR i) =
        ∑ j ∈ Finset.Iio i, (muReal w i j * Real.sqrt (rReal w dR j)) • stdBasisVec j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : j < i := Finset.mem_Iio.mp hj
      rw [ih j hji, Submodule.starProjection_singleton]
      have hrj_pos : 0 < rReal w dR j := rReal_pos hdR hR j
      have hrj_ne : rReal w dR j ≠ 0 := ne_of_gt hrj_pos
      have hnorm : ‖Real.sqrt (rReal w dR j) • stdBasisVec j‖ ^ 2 = rReal w dR j := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
          show ‖stdBasisVec j‖ = 1 from (EuclideanSpace.basisFun (Fin 5) ℝ).orthonormal.1 j,
          mul_one, Real.sq_sqrt (le_of_lt hrj_pos)]
      have hinner : inner ℝ (Real.sqrt (rReal w dR j) • stdBasisVec j) (witnessBasis w dR i) =
          muReal w i j * rReal w dR j := by
        rw [inner_smul_left, RCLike.conj_to_real]
        have hdot : inner ℝ (stdBasisVec j) (witnessBasis w dR i) =
            muReal w i j * Real.sqrt (rReal w dR j) := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          simp only [star_trivial, stdBasisVec_ofLp, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, witnessBasis_ofLp]
        rw [hdot]
        calc Real.sqrt (rReal w dR j) * (muReal w i j * Real.sqrt (rReal w dR j))
            = muReal w i j * (Real.sqrt (rReal w dR j) ^ 2) := by ring
          _ = muReal w i j * rReal w dR j := by rw [Real.sq_sqrt (le_of_lt hrj_pos)]
      rw [hnorm, hinner]
      simp only [RCLike.ofReal_real_eq_id, id_eq]
      rw [mul_div_cancel_right₀ _ hrj_ne, smul_smul]
    rw [hsum, witnessBasis_eq_sum dR hdne i, add_sub_cancel_right]

theorem witnessBasis_gramSchmidt_norm_sq {w : IntWitness} {dR : Int}
    (hd : 0 < w.dMu) (hdR : 0 < dR) (hR : ∀ m : Fin 5, 0 < w.R m) (i : Fin 5) :
    ‖InnerProductSpace.gramSchmidt ℝ (witnessBasis w dR) i‖ ^ 2 = rReal w dR i := by
  rw [witnessBasis_gramSchmidt hd hdR hR i, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),
    show ‖stdBasisVec i‖ = 1 from (EuclideanSpace.basisFun (Fin 5) ℝ).orthonormal.1 i,
    mul_one, Real.sq_sqrt (rReal_nonneg hdR hR i)]

theorem witnessBasis_gsoCoeff {w : IntWitness} {dR : Int}
    (hd : 0 < w.dMu) (hdR : 0 < dR) (hR : ∀ m : Fin 5, 0 < w.R m) (i j : Fin 5) :
    gsoCoeff (witnessBasis w dR) i j = muReal w i j := by
  unfold gsoCoeff
  rw [witnessBasis_gramSchmidt_norm_sq hd hdR hR j, witnessBasis_gramSchmidt hd hdR hR j,
    inner_smul_right]
  have hrj_pos : 0 < rReal w dR j := rReal_pos hdR hR j
  have hdot : inner ℝ (witnessBasis w dR i) (stdBasisVec j) =
      muReal w i j * Real.sqrt (rReal w dR j) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [star_trivial, stdBasisVec_ofLp, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, witnessBasis_ofLp]
  rw [hdot]
  calc Real.sqrt (rReal w dR j) * (muReal w i j * Real.sqrt (rReal w dR j)) / rReal w dR j
      = muReal w i j * (Real.sqrt (rReal w dR j) ^ 2) / rReal w dR j := by ring
    _ = muReal w i j * rReal w dR j / rReal w dR j := by rw [Real.sq_sqrt (le_of_lt hrj_pos)]
    _ = muReal w i j := mul_div_cancel_right₀ _ (ne_of_gt hrj_pos)

/-! ### Exact Orthogonal Projection `projOrtho` and Projected-SVP Bridge -/

theorem witnessBasis_projOrtho_ofLp {w : IntWitness} {dR : Int}
    (hd : 0 < w.dMu) (hdR : 0 < dR) (hR : ∀ m : Fin 5, 0 < w.R m)
    (k : Fin 5) (v : EuclideanSpace ℝ (Fin 5)) (m : Fin 5) :
    (projOrtho (witnessBasis w dR) k v).ofLp m = if k ≤ m then v.ofLp m else 0 := by
  let b := witnessBasis w dR
  let u : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 (fun j : Fin 5 ↦ if k ≤ j then v.ofLp j else 0)
  have hproj : projOrtho b k v = u := by
    unfold projOrtho
    apply Submodule.eq_starProjection_of_mem_orthogonal
    · rw [Submodule.mem_orthogonal]
      intro z hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨j, hj, rfl⟩
        have hjk : j < k := hj
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        simp only [u, star_trivial]
        by_cases hkl : k ≤ l
        · have hjl : j < l := lt_of_lt_of_le hjk hkl
          rw [witnessBasis_ofLp_gt w dR hjl, mul_zero]
        · simp [hkl]
      · simp
      · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
      · intro a x _ hx; rw [inner_smul_left, hx, mul_zero]
    · apply Submodule.le_orthogonal_orthogonal
      rw [← InnerProductSpace.span_gramSchmidt_Iio ℝ b k]
      have hdiff : v - u =
          ∑ j ∈ Finset.Iio k,
            (v.ofLp j / Real.sqrt (rReal w dR j)) • InnerProductSpace.gramSchmidt ℝ b j := by
        ext l
        simp only [WithLp.ofLp_sub, Pi.sub_apply, ofLp_sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
          smul_eq_mul, u]
        by_cases hkl : k ≤ l
        · simp only [hkl, ↓reduceIte, sub_self]
          symm
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          rw [witnessBasis_gramSchmidt hd hdR hR j, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
            stdBasisVec_ofLp]
          have hlj : l ≠ j := ne_of_gt (lt_of_lt_of_le (Finset.mem_Iio.mp hj) hkl)
          simp [hlj]
        · have hlk : l < k := not_le.mp hkl
          simp only [hkl, ↓reduceIte, sub_zero]
          symm
          rw [Finset.sum_eq_single l]
          · rw [witnessBasis_gramSchmidt hd hdR hR l, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
              stdBasisVec_ofLp]
            simp only [↓reduceIte, mul_one]
            exact div_mul_cancel₀ _ (ne_of_gt (Real.sqrt_pos.mpr (rReal_pos hdR hR l)))
          · intro j _ hjl
            rw [witnessBasis_gramSchmidt hd hdR hR j, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
              stdBasisVec_ofLp]
            simp [Ne.symm hjl]
          · intro hl; exact absurd (Finset.mem_Iio.mpr hlk) hl
      rw [hdiff]
      refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨j, Finset.mem_Iio.mp hj, rfl⟩
  rw [hproj]

theorem witnessBasis_projOrtho_self {w : IntWitness} {dR : Int}
    (hd : 0 < w.dMu) (hdR : 0 < dR) (hR : ∀ m : Fin 5, 0 < w.R m) (k : Fin 5) :
    projOrtho (witnessBasis w dR) k (witnessBasis w dR k) =
      InnerProductSpace.gramSchmidt ℝ (witnessBasis w dR) k := by
  ext m
  rw [witnessBasis_projOrtho_ofLp hd hdR hR, witnessBasis_gramSchmidt hd hdR hR,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, stdBasisVec_ofLp]
  by_cases hmk : m = k
  · subst hmk
    simp only [le_rfl, ↓reduceIte, mul_one, witnessBasis_ofLp, muReal_self (ne_of_gt hd), one_mul]
  · simp only [hmk, ↓reduceIte, mul_zero]
    by_cases hkm : k ≤ m
    · simp only [hkm, ↓reduceIte, witnessBasis_ofLp,
        muReal_eq_zero_of_lt w (lt_of_le_of_ne hkm (Ne.symm hmk)), zero_mul]
    · simp [hkm]

private lemma linComb_ofLp (w : IntWitness) (dR : Int) (x : Fin 5 → ℤ) (m : Fin 5) :
    (∑ i : Fin 5, (x i : ℝ) • witnessBasis w dR i).ofLp m =
      Real.sqrt (rReal w dR m) *
        (∑ i : Fin 5, (x i : ℝ) * (w.U i m : ℝ)) / (w.dMu : ℝ) := by
  simp only [ofLp_sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, witnessBasis_ofLp,
    muReal]
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma linComb_ofLp_sq {w : IntWitness} {dR : Int}
    (hd : 0 < w.dMu) (hdR : 0 < dR) (hR : ∀ m : Fin 5, 0 < w.R m)
    (x : Fin 5 → ℤ) (m : Fin 5) :
    ((dR : ℝ) * (w.dMu : ℝ) ^ 2) *
      ((∑ i : Fin 5, (x i : ℝ) • witnessBasis w dR i).ofLp m) ^ 2 =
      (w.R m : ℝ) * (∑ i : Fin 5, (x i : ℝ) * (w.U i m : ℝ)) ^ 2 := by
  rw [linComb_ofLp]
  have hd_ne : (w.dMu : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hd)
  have hdR_ne : (dR : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hdR)
  have hsq : Real.sqrt (rReal w dR m) ^ 2 = (w.R m : ℝ) / (dR : ℝ) := by
    rw [Real.sq_sqrt (rReal_nonneg hdR hR m), rReal]
  calc ((dR : ℝ) * (w.dMu : ℝ) ^ 2) *
        (Real.sqrt (rReal w dR m) * (∑ i : Fin 5, (x i : ℝ) * (w.U i m : ℝ)) / (w.dMu : ℝ)) ^ 2
      = ((dR : ℝ) * (Real.sqrt (rReal w dR m) ^ 2)) *
          ((w.dMu : ℝ) ^ 2 / (w.dMu : ℝ) ^ 2) *
          (∑ i : Fin 5, (x i : ℝ) * (w.U i m : ℝ)) ^ 2 := by ring
    _ = ((dR : ℝ) * ((w.R m : ℝ) / (dR : ℝ))) * 1 *
          (∑ i : Fin 5, (x i : ℝ) * (w.U i m : ℝ)) ^ 2 := by
        rw [hsq, div_self (pow_ne_zero 2 hd_ne)]
    _ = (w.R m : ℝ) * (∑ i : Fin 5, (x i : ℝ) * (w.U i m : ℝ)) ^ 2 := by
        rw [mul_div_cancel₀ _ hdR_ne, mul_one]

private lemma sum_U_4 (w : IntWitness) (x : Fin 5 → ℤ) :
    (w.R 4 : ℝ) * (∑ i : Fin 5, (x i : ℝ) * (w.U i 4 : ℝ)) ^ 2 = (term4 w (x 4) : ℝ) := by
  rw [Fin.sum_univ_five]
  change (w.r4 : ℝ) * ((x 0 : ℝ) * (0 : ℤ) + (x 1 : ℝ) * (0 : ℤ) + (x 2 : ℝ) * (0 : ℤ) +
    (x 3 : ℝ) * (0 : ℤ) + (x 4 : ℝ) * (w.dMu : ℝ)) ^ 2 = (term4 w (x 4) : ℝ)
  simp only [term4, s4, Int.cast_mul, Int.cast_zero]
  ring

private lemma sum_U_3 (w : IntWitness) (x : Fin 5 → ℤ) :
    (w.R 3 : ℝ) * (∑ i : Fin 5, (x i : ℝ) * (w.U i 3 : ℝ)) ^ 2 = (term3 w (x 3) (x 4) : ℝ) := by
  rw [Fin.sum_univ_five]
  change (w.r3 : ℝ) * ((x 0 : ℝ) * (0 : ℤ) + (x 1 : ℝ) * (0 : ℤ) + (x 2 : ℝ) * (0 : ℤ) +
    (x 3 : ℝ) * (w.dMu : ℝ) + (x 4 : ℝ) * (w.u43 : ℝ)) ^ 2 = (term3 w (x 3) (x 4) : ℝ)
  simp only [term3, s3, Int.cast_add, Int.cast_mul, Int.cast_zero]
  ring

private lemma sum_U_2 (w : IntWitness) (x : Fin 5 → ℤ) :
    (w.R 2 : ℝ) * (∑ i : Fin 5, (x i : ℝ) * (w.U i 2 : ℝ)) ^ 2 =
      (term2 w (x 2) (x 3) (x 4) : ℝ) := by
  rw [Fin.sum_univ_five]
  change (w.r2 : ℝ) * ((x 0 : ℝ) * (0 : ℤ) + (x 1 : ℝ) * (0 : ℤ) + (x 2 : ℝ) * (w.dMu : ℝ) +
    (x 3 : ℝ) * (w.u32 : ℝ) + (x 4 : ℝ) * (w.u42 : ℝ)) ^ 2 = (term2 w (x 2) (x 3) (x 4) : ℝ)
  simp only [term2, s2, Int.cast_add, Int.cast_mul, Int.cast_zero]
  ring

private lemma sum_U_1 (w : IntWitness) (x : Fin 5 → ℤ) :
    (w.R 1 : ℝ) * (∑ i : Fin 5, (x i : ℝ) * (w.U i 1 : ℝ)) ^ 2 =
      (term1 w (x 1) (x 2) (x 3) (x 4) : ℝ) := by
  rw [Fin.sum_univ_five]
  change (w.r1 : ℝ) * ((x 0 : ℝ) * (0 : ℤ) + (x 1 : ℝ) * (w.dMu : ℝ) + (x 2 : ℝ) * (w.u21 : ℝ) +
    (x 3 : ℝ) * (w.u31 : ℝ) + (x 4 : ℝ) * (w.u41 : ℝ)) ^ 2 =
    (term1 w (x 1) (x 2) (x 3) (x 4) : ℝ)
  simp only [term1, s1, Int.cast_add, Int.cast_mul, Int.cast_zero]
  ring

private lemma sum_U_0 (w : IntWitness) (x : Fin 5 → ℤ) :
    (w.R 0 : ℝ) * (∑ i : Fin 5, (x i : ℝ) * (w.U i 0 : ℝ)) ^ 2 =
      (term0 w (x 0) (x 1) (x 2) (x 3) (x 4) : ℝ) := by
  rw [Fin.sum_univ_five]
  change (w.r0 : ℝ) * ((x 0 : ℝ) * (w.dMu : ℝ) + (x 1 : ℝ) * (w.u10 : ℝ) +
    (x 2 : ℝ) * (w.u20 : ℝ) + (x 3 : ℝ) * (w.u30 : ℝ) + (x 4 : ℝ) * (w.u40 : ℝ)) ^ 2 =
    (term0 w (x 0) (x 1) (x 2) (x 3) (x 4) : ℝ)
  simp only [term0, s0, Int.cast_add, Int.cast_mul]
  ring

/-- Exact algebraic bridge between the real projected norm squared and the cleared-denominator
integer quadratic form `Qint w k x`. -/
theorem scaled_projOrtho_norm_sq_eq_Qint {w : IntWitness} {dR : Int}
    (hd : 0 < w.dMu) (hdR : 0 < dR) (hR : ∀ m : Fin 5, 0 < w.R m)
    (k : Fin 5) (x : Fin 5 → ℤ) :
    ((dR : ℝ) * (w.dMu : ℝ) ^ 2) *
      ‖projOrtho (witnessBasis w dR) k (∑ i : Fin 5, (x i : ℝ) • witnessBasis w dR i)‖ ^ 2 =
      (Qint w k x : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  have hsum :
      ∑ m : Fin 5, ((dR : ℝ) * (w.dMu : ℝ) ^ 2) *
        ‖(projOrtho (witnessBasis w dR) k
          (∑ i : Fin 5, (x i : ℝ) • witnessBasis w dR i)).ofLp m‖ ^ 2 =
      ∑ m : Fin 5, if k ≤ m then
        (w.R m : ℝ) * (∑ i : Fin 5, (x i : ℝ) * (w.U i m : ℝ)) ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [witnessBasis_projOrtho_ofLp hd hdR hR, Real.norm_eq_abs, sq_abs]
    split_ifs with hkm
    · exact linComb_ofLp_sq hd hdR hR x m
    · simp
  rw [hsum, Fin.sum_univ_five, sum_U_0, sum_U_1, sum_U_2, sum_U_3, sum_U_4]
  fin_cases k
  · simp [Qint, Q0]; ring
  · simp [Qint, Q1]; ring
  · simp [Qint, Q2]; ring
  · simp [Qint, Q3]; ring
  · simp [Qint, Q4]

theorem exists_nonzero_tail_of_projOrtho_ne_zero {w : IntWitness} {dR : Int}
    (hd : 0 < w.dMu) (hdR : 0 < dR) (hR : ∀ m : Fin 5, 0 < w.R m)
    {k : Fin 5} {x : Fin 5 → ℤ}
    (hne : projOrtho (witnessBasis w dR) k (∑ i : Fin 5, (x i : ℝ) • witnessBasis w dR i) ≠ 0) :
    ∃ i : Fin 5, k ≤ i ∧ x i ≠ 0 := by
  by_contra h
  push Not at h
  apply hne
  ext m
  rw [witnessBasis_projOrtho_ofLp hd hdR hR]
  simp only [PiLp.zero_apply]
  split_ifs with hkm
  · rw [linComb_ofLp]
    have hsum : ∑ i : Fin 5, (x i : ℝ) * (w.U i m : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases him : i < m
      · rw [U_eq_zero_of_lt w him, Int.cast_zero, mul_zero]
      · have hki : k ≤ i := le_trans hkm (not_lt.mp him)
        rw [h i hki, Int.cast_zero, zero_mul]
    rw [hsum, mul_zero, zero_div]
  · rfl

/-- Master bridge theorem: any `IntWitness` passing `checkHKZ w = true` with positive `dR`
yields a genuinely textbook **HKZ-reduced** basis `witnessBasis w dR` in `EuclideanSpace ℝ (Fin 5)`. -/
theorem witnessBasis_isHKZReduced {w : IntWitness} {dR : Int}
    (hdR : 0 < dR) (hchk : checkHKZ w = true) :
    IsHKZReduced (witnessBasis w dR) := by
  obtain ⟨hd, hR, hsr, hsvp⟩ := checkHKZ_sound hchk
  refine ⟨witnessBasis_linearIndependent hd hdR hR, ?_, ?_⟩
  · intro i j hji
    rw [witnessBasis_gsoCoeff hd hdR hR i j]
    unfold muReal
    have hd_pos : (0 : ℝ) < (w.dMu : ℝ) := Int.cast_pos.mpr hd
    rw [abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]
    have hnat := hsr i j hji
    have hnatR : (2 : ℝ) * ((w.U i j).natAbs : ℝ) ≤ (w.dMu.natAbs : ℝ) := by exact_mod_cast hnat
    have habs_u : |(w.U i j : ℝ)| = ((w.U i j).natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have habs_d : (w.dMu : ℝ) = (w.dMu.natAbs : ℝ) := by
      have : |(w.dMu : ℝ)| = ((w.dMu).natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [abs_of_pos hd_pos] at this
      exact this
    linarith
  · intro k x hne
    have hnz := exists_nonzero_tail_of_projOrtho_ne_zero hd hdR hR hne
    have hint := hsvp k x hnz
    have hscale_pos : (0 : ℝ) < (dR : ℝ) * (w.dMu : ℝ) ^ 2 :=
      mul_pos (Int.cast_pos.mpr hdR) (pow_pos (Int.cast_pos.mpr hd) 2)
    have hreal : ((w.dMu * w.dMu * w.R k : ℤ) : ℝ) ≤ (Qint w k x : ℝ) := by exact_mod_cast hint
    rw [← scaled_projOrtho_norm_sq_eq_Qint hd hdR hR k x] at hreal
    rw [witnessBasis_gramSchmidt_norm_sq hd hdR hR k]
    have hmul : ((dR : ℝ) * (w.dMu : ℝ) ^ 2) * rReal w dR k =
        ((w.dMu * w.dMu * w.R k : ℤ) : ℝ) := by
      unfold rReal
      have hdR_ne : (dR : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hdR)
      simp only [Int.cast_mul]
      field_simp [hdR_ne]
    rw [← hmul] at hreal
    exact le_of_mul_le_mul_left hreal hscale_pos

/-- Equivalent projected-SVP formulation restricting the sum to `i ≥ k` with `∃ i ≥ k, x i ≠ 0`. -/
theorem witnessBasis_projectedSVP_tail {w : IntWitness} {dR : Int}
    (hdR : 0 < dR) (hchk : checkHKZ w = true)
    (k : Fin 5) (x : Fin 5 → ℤ) (hnz : ∃ i : Fin 5, k ≤ i ∧ x i ≠ 0) :
    ‖InnerProductSpace.gramSchmidt ℝ (witnessBasis w dR) k‖ ^ 2 ≤
      ‖projOrtho (witnessBasis w dR) k
        (∑ i : Fin 5, if k ≤ i then (x i : ℝ) • witnessBasis w dR i else 0)‖ ^ 2 := by
  obtain ⟨hd, hR, _, hsvp⟩ := checkHKZ_sound hchk
  let x' : Fin 5 → ℤ := fun i ↦ if k ≤ i then x i else 0
  have hsum_eq :
      (∑ i : Fin 5, if k ≤ i then (x i : ℝ) • witnessBasis w dR i else 0) =
      (∑ i : Fin 5, (x' i : ℝ) • witnessBasis w dR i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hki : k ≤ i <;> simp [x', hki]
  rw [hsum_eq]
  have hnz' : ∃ i : Fin 5, k ≤ i ∧ x' i ≠ 0 := by
    obtain ⟨i, hki, hxi⟩ := hnz
    exact ⟨i, hki, by simp [x', hki, hxi]⟩
  have hint := hsvp k x' hnz'
  have hscale_pos : (0 : ℝ) < (dR : ℝ) * (w.dMu : ℝ) ^ 2 :=
    mul_pos (Int.cast_pos.mpr hdR) (pow_pos (Int.cast_pos.mpr hd) 2)
  have hreal : ((w.dMu * w.dMu * w.R k : ℤ) : ℝ) ≤ (Qint w k x' : ℝ) := by exact_mod_cast hint
  rw [← scaled_projOrtho_norm_sq_eq_Qint hd hdR hR k x'] at hreal
  rw [witnessBasis_gramSchmidt_norm_sq hd hdR hR k]
  have hmul : ((dR : ℝ) * (w.dMu : ℝ) ^ 2) * rReal w dR k =
      ((w.dMu * w.dMu * w.R k : ℤ) : ℝ) := by
    unfold rReal
    have hdR_ne : (dR : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hdR)
    simp only [Int.cast_mul]
    field_simp [hdR_ne]
  rw [← hmul] at hreal
  exact le_of_mul_le_mul_left hreal hscale_pos

/-! ### Determinant, Gram Determinant, and `ZLattice.covolume` Identities -/

theorem det_basisMatrix_witness {w : IntWitness} {dR : Int} (hd : 0 < w.dMu) :
    (basisMatrix (witnessBasis w dR)).det = ∏ i : Fin 5, Real.sqrt (rReal w dR i) := by
  have htri : (basisMatrix (witnessBasis w dR)).IsLowerTriangular := by
    intro i j hij
    exact witnessBasis_ofLp_gt w dR hij
  rw [Matrix.det_of_isLowerTriangular _ htri]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact witnessBasis_ofLp_self dR (ne_of_gt hd) i

theorem det_basisMatrix_sq_eq_prod_gramSchmidt {w : IntWitness} {dR : Int}
    (hd : 0 < w.dMu) (hdR : 0 < dR) (hR : ∀ m : Fin 5, 0 < w.R m) :
    (basisMatrix (witnessBasis w dR)).det ^ 2 =
      ∏ i : Fin 5, ‖InnerProductSpace.gramSchmidt ℝ (witnessBasis w dR) i‖ ^ 2 := by
  rw [det_basisMatrix_witness hd, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [witnessBasis_gramSchmidt_norm_sq hd hdR hR i, Real.sq_sqrt (rReal_nonneg hdR hR i)]

theorem det_gramMatrix_eq_prod_gramSchmidt {w : IntWitness} {dR : Int}
    (hd : 0 < w.dMu) (hdR : 0 < dR) (hR : ∀ m : Fin 5, 0 < w.R m) :
    (gramMatrix (witnessBasis w dR)).det =
      ∏ i : Fin 5, ‖InnerProductSpace.gramSchmidt ℝ (witnessBasis w dR) i‖ ^ 2 := by
  rw [det_gramMatrix_eq_sq_det_basisMatrix, det_basisMatrix_sq_eq_prod_gramSchmidt hd hdR hR]

/-- The measure-theoretic `ZLattice.covolume` squared of `Λ = span ℤ (range b)` equals
`∏ i, ‖b*_i‖² = det(Gram(b))`. -/
theorem covolume_sq_eq_prod_gramSchmidt {w : IntWitness} {dR : Int}
    (hd : 0 < w.dMu) (hdR : 0 < dR) (hR : ∀ m : Fin 5, 0 < w.R m) :
    (ZLattice.covolume
      (Submodule.span ℤ (Set.range (witnessModuleBasis hd hdR hR)))) ^ 2 =
      ∏ i : Fin 5, ‖InnerProductSpace.gramSchmidt ℝ (witnessBasis w dR) i‖ ^ 2 := by
  let b := witnessModuleBasis hd hdR hR
  let L : Submodule ℤ (EuclideanSpace ℝ (Fin 5)) := Submodule.span ℤ (Set.range b)
  let e : (Fin 5 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 5) := (EuclideanSpace.equiv (Fin 5) ℝ).symm
  have he : MeasureTheory.MeasurePreserving e MeasureTheory.volume MeasureTheory.volume :=
    PiLp.volume_preserving_toLp (Fin 5)
  have hcov : ZLattice.covolume L =
      ZLattice.covolume (ZLattice.comap ℝ L e.toLinearMap) :=
    (ZLattice.covolume_comap L MeasureTheory.volume MeasureTheory.volume he).symm
  let bL : Module.Basis (Fin 5) ℤ L :=
    Module.Basis.span (b.linearIndependent.restrict_scalars' ℤ)
  let bComap : Module.Basis (Fin 5) ℤ (ZLattice.comap ℝ L e.toLinearMap) :=
    bL.ofZLatticeComap ℝ L e.toLinearEquiv
  have hdet : ZLattice.covolume (ZLattice.comap ℝ L e.toLinearMap) =
      |(Matrix.of ((↑) ∘ bComap)).det| :=
    ZLattice.covolume_eq_det (ZLattice.comap ℝ L e.toLinearMap) bComap
  have hmat : Matrix.of ((↑) ∘ bComap) = basisMatrix (witnessBasis w dR) := by
    ext i j
    simp only [Matrix.of_apply, Function.comp_apply, bComap, Module.Basis.ofZLatticeComap_apply,
      bL, basisMatrix, e]
    rw [Module.Basis.span_apply]
    change (b i).ofLp j = (witnessBasis w dR i).ofLp j
    rw [coe_witnessModuleBasis]
  rw [hcov, hdet, hmat, sq_abs, det_basisMatrix_sq_eq_prod_gramSchmidt hd hdR hR]

end HKZ5
