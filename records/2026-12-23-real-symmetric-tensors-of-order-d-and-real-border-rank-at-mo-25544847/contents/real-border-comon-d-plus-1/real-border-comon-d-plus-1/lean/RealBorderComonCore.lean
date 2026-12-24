import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Instances.Matrix

/-!
# Algebraic, Combinatorial, and Border-Rank Cores for Real Border Comon through `d + 1`

This file formalizes the core algebraic, combinatorial, linear-algebraic, and topological
border-rank obstructions used in the proof of Real Border Comon's Conjecture through ordinary real
border rank `d + 1` for all orders `d ≥ 3` and all dimensions `n ≥ 1`.

All proofs use standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`), with zero
`sorry` and no compiler-trusted evaluation tactics.

Main verified theorems:
1. `weierstrass_four_cube_identity`: exact 4-cube real Weierstrass limit identity for ternary
   cubics (`n = 3, d = 3`).
2. `aronholdM8_det_eq_zero_of_rank_le_three` and `not_borderRankLe3_of_aronhold_det_ne_zero`:
   the `8 × 8` Koszul–Ottaviani (Aronhold) matrix vanishes in determinant on every ordinary
   (not necessarily symmetric) tensor of rank `≤ 3` over any field, hence on every real tensor of
   ordinary real border rank `≤ 3`.
3. `aronhold_II3a_borderRank_gt_three`, `aronhold_II3b_borderRank_gt_three`,
   `aronhold_II2a_borderRank_gt_three`, `aronhold_II2b_borderRank_gt_three`:
   via exact integer Pfaffian adjugates `M * N = c • I`, all four contraction cubic families have
   ordinary real border rank strictly greater than `3` whenever their defining real factor is
   nonzero.
4. `cubic_x_mul_sum_sq_not_real_split` and `sum_sq_not_real_product`:
   exact real irreducibility of `x^2 + y^2` and `K * x * (x^2 + y^2)` (`K ≠ 0`), proving that
   cubic Hessians with a factor `x^2 + y^2` cannot split into three real linear forms.
5. `petersen_not_two_colorable` and `two_slot_petersen_obstruction`:
   the Petersen graph `KG(5, 2)` admits no proper 2-coloring, and no 4-slot assignment of 2-term
   killers in `{Y, Z}` can keep all disjoint pairs distinct across distinct slots.
6. `ii3b_brahmagupta_no_real_zero` and `ii3b_scheme_elimination`:
   exact Brahmagupta–Fibonacci real-zero obstruction and local-ring scheme elimination for Case B
   of II.3b at `d = 4`.
7. `q3_regular_polygon_identity` and `macaulay_sperner_le_k_add_one`:
   exact all-`m` odd regular `(2m-1)`-gon identity on `Q_3 = x^2 + y^2` and the all-`k ≥ 5`
   Macaulay Sperner bound `≤ k + 1`.
8. `way2_constant_space_commuting_surjection`:
   abstract linear-algebraic core of the Way 2 (Condition (B) failure) obstruction: commuting
   surjective contractions `p₁(e₁)(U) = D₁` and `p₂(e₂)(U) = D₂` force `p₂(e₂) '' D₁ = p₁(e₁) '' D₂`
   to be a single constant subspace `E` containing `p₁(e₁)(p₂(e₂)(T))` for all `(e₁, e₂)`.
-/

namespace RealBorderComonCore

open Matrix Module Submodule LinearMap

/-! ## Section 1: Real Ternary Cubic 4-Cube Weierstrass Identity (`n = 3, d = 3`) -/

/-- Exact polynomial identity behind the 4-cube real border-rank limit for every real Weierstrass
ternary cubic `y^2 z - x^3 - a x z^2 - b z^3`. -/
theorem weierstrass_four_cube_identity {R : Type*} [CommRing R] (x y z a b ε : R) :
    (z + ε * y) ^ 3 + (z - ε * y) ^ 3 - 2 * (z + a * ε ^ 2 * x + b * ε ^ 2 * z) ^ 3
      - 6 * ε ^ 2 * x ^ 3 =
    6 * ε ^ 2 * (y ^ 2 * z - x ^ 3 - a * x * z ^ 2 - b * z ^ 3)
      - 6 * ε ^ 4 * z * (a * x + b * z) ^ 2 - 2 * ε ^ 6 * (a * x + b * z) ^ 3 := by
  ring

/-! ## Section 2: `8 × 8` Koszul–Ottaviani (Aronhold) Matrix and Border Rank `> 3` -/

/-- A `3 × 3 × 3` tensor over `R`. -/
abbrev Tensor3 (R : Type*) := Fin 3 → Fin 3 → Fin 3 → R

/-- Ordinary (not necessarily symmetric) rank-1 tensor `u ⊗ v ⊗ w`. -/
def rankOneTensor {R : Type*} [Mul R] (u v w : Fin 3 → R) : Tensor3 R :=
  fun i j k ↦ u i * v j * w k

/-- Fast O(1)-indexed 3-vector helper for matrix/tensor definitions. -/
def vec3 {α : Type*} (a0 a1 a2 : α) : Fin 3 → α
  | ⟨0, _⟩ => a0
  | ⟨1, _⟩ => a1
  | ⟨2, _⟩ => a2

@[simp] lemma vec3_mk0 {α : Type*} (a0 a1 a2 : α) (h : 0 < 3) : vec3 a0 a1 a2 ⟨0, h⟩ = a0 := rfl
@[simp] lemma vec3_mk1 {α : Type*} (a0 a1 a2 : α) (h : 1 < 3) : vec3 a0 a1 a2 ⟨1, h⟩ = a1 := rfl
@[simp] lemma vec3_mk2 {α : Type*} (a0 a1 a2 : α) (h : 2 < 3) : vec3 a0 a1 a2 ⟨2, h⟩ = a2 := rfl
@[simp] lemma vec3_zero {α : Type*} (a0 a1 a2 : α) : vec3 a0 a1 a2 0 = a0 := rfl
@[simp] lemma vec3_one {α : Type*} (a0 a1 a2 : α) : vec3 a0 a1 a2 1 = a1 := rfl
@[simp] lemma vec3_two {α : Type*} (a0 a1 a2 : α) : vec3 a0 a1 a2 2 = a2 := rfl

/-- Levi-Civita symbol `ε_{ijk}` on `Fin 3`. -/
def leviCivita : Fin 3 → Fin 3 → Fin 3 → ℤ :=
  vec3
    (vec3 (vec3 0 0 0) (vec3 0 0 1) (vec3 0 (-1) 0))
    (vec3 (vec3 0 0 (-1)) (vec3 0 0 0) (vec3 1 0 0))
    (vec3 (vec3 0 1 0) (vec3 (-1) 0 0) (vec3 0 0 0))

/-- The `9 × 9` Koszul flattening `K(T)_{(i,a),(j,b)} = ∑_k ε_{ijk} T(k, a, b)`. -/
def koszulM9 {R : Type*} [CommRing R] (T : Tensor3 R) :
    Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) R :=
  fun p q ↦ ∑ k : Fin 3, (leviCivita p.1 q.1 k : R) * T k p.2 q.2

/-- The `9 × 8` inclusion matrix of the standard basis of `sl_3` into `M_3 = R^{3×3}`. -/
def sl3BasisMat {R : Type*} [CommRing R] : Matrix (Fin 3 × Fin 3) (Fin 8) R :=
  fun p q ↦
    match q.1, p.1.1, p.2.1 with
    | 0, 0, 0 => 1
    | 0, 1, 1 => -1
    | 1, 1, 1 => 1
    | 1, 2, 2 => -1
    | 2, 0, 1 => 1
    | 3, 0, 2 => 1
    | 4, 1, 2 => 1
    | 5, 1, 0 => 1
    | 6, 2, 0 => 1
    | 7, 2, 1 => 1
    | _, _, _ => 0

/-- The `8 × 8` Koszul–Ottaviani (Aronhold) matrix `M_8(T) = Bᵀ K(T) B`. -/
def aronholdM8 {R : Type*} [CommRing R] (T : Tensor3 R) : Matrix (Fin 8) (Fin 8) R :=
  (sl3BasisMat (R := R))ᵀ * koszulM9 T * sl3BasisMat

/-- Additivity of `koszulM9`. -/
lemma koszulM9_add {R : Type*} [CommRing R] (S T : Tensor3 R) :
    koszulM9 (fun i j k ↦ S i j k + T i j k) = koszulM9 S + koszulM9 T := by
  ext p q
  simp [koszulM9, mul_add, Finset.sum_add_distrib]

/-- Additivity of `aronholdM8`. -/
lemma aronholdM8_add {R : Type*} [CommRing R] (S T : Tensor3 R) :
    aronholdM8 (fun i j k ↦ S i j k + T i j k) = aronholdM8 S + aronholdM8 T := by
  simp only [aronholdM8, koszulM9_add, Matrix.mul_add, Matrix.add_mul]

/-- The `8 × 8` Koszul–Ottaviani matrix is skew-symmetric for every symmetric tensor `T`. -/
theorem aronholdM8_skew {R : Type*} [CommRing R] (T : Tensor3 R)
    (hsym : ∀ k a b, T k a b = T k b a) :
    (aronholdM8 T)ᵀ = -aronholdM8 T := by
  have hK : (koszulM9 T)ᵀ = -koszulM9 T := by
    ext p q
    simp only [Matrix.transpose_apply, Matrix.neg_apply, koszulM9, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hsym k q.2 p.2]
    rcases p with ⟨p1, p2⟩
    rcases q with ⟨q1, q2⟩
    fin_cases p1 <;> fin_cases q1 <;> fin_cases k <;> simp [leviCivita]
  simp only [aronholdM8, Matrix.transpose_mul, Matrix.transpose_transpose, hK,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]

/-- The cross-product skew matrix `[u]_×` of a vector `u : Fin 3 → R`. -/
def crossMat {R : Type*} [CommRing R] (u : Fin 3 → R) : Matrix (Fin 3) (Fin 3) R :=
  fun i j ↦ ∑ k : Fin 3, (leviCivita i j k : R) * u k

/-- For any ordinary rank-1 tensor `u ⊗ v ⊗ w`, `koszulM9` factors as `[u]_× ⊗ (v wᵀ)`. -/
lemma koszulM9_rankOne {R : Type*} [CommRing R] (u v w : Fin 3 → R) :
    koszulM9 (rankOneTensor u v w) =
      fun p q ↦ crossMat u p.1 q.1 * (v p.2 * w q.2) := by
  ext p q
  simp only [koszulM9, rankOneTensor, crossMat, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- The image of `crossMat u` is orthogonal to `u` (hence has rank `≤ 2` over any field). -/
lemma crossMat_dot_left {R : Type*} [CommRing R] (u x : Fin 3 → R) :
    ∑ i : Fin 3, u i * (crossMat u *ᵥ x) i = 0 := by
  simp only [Matrix.mulVec, dotProduct, crossMat, Fin.sum_univ_three, leviCivita]
  norm_num
  ring

/-- Every ordinary rank-1 tensor `u ⊗ v ⊗ w` has `rank(koszulM9 (u ⊗ v ⊗ w)) ≤ 2` over any field. -/
theorem koszulM9_rankOne_rank_le_two {K : Type*} [Field K] (u v w : Fin 3 → K) :
    Module.finrank K (LinearMap.range (Matrix.toLin' (koszulM9 (rankOneTensor u v w)))) ≤ 2 := by
  -- Every output vector `y = koszulM9 (u ⊗ v ⊗ w) *ᵥ x` is a scalar multiple of `(crossMat u *ᵥ z) ⊗ v`
  -- where `z j = ∑ b, w b * x (j, b)`.
  -- Construct an explicit 2-generator spanning set for the range of `crossMat u`:
  -- Wait: if `u = 0`, `koszulM9 = 0`, finrank = 0 ≤ 2.
  -- If `u ≠ 0`, pick a nonzero coordinate of `u`: the other two columns of `crossMat u` span all
  -- columns! Even simpler: define `S : Submodule K (Fin 3 × Fin 3 → K)` as the image of
  -- `g : (Fin 3 → K) →ₗ[K] (Fin 3 × Fin 3 → K)` sending `a ↦ fun (i, a') ↦ a i * v a'`
  -- restricted to `{a : Fin 3 → K | ∑ i, u i * a i = 0}`!
  by_cases hu : u = 0
  · have hzero : koszulM9 (rankOneTensor u v w) = 0 := by
      ext p q
      simp [koszulM9, rankOneTensor, hu]
    rw [hzero, map_zero, LinearMap.range_zero, finrank_bot]
    exact Nat.zero_le 2
  · -- Define the linear functional `φ(a) = ∑ i, u i * a i` on `Fin 3 → K`
    let φ : (Fin 3 → K) →ₗ[K] K :=
      { toFun := fun a ↦ ∑ i : Fin 3, u i * a i
        map_add' := fun a b ↦ by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c a ↦ by simp [mul_left_comm, ← Finset.mul_sum] }
    have hsurj : LinearMap.range φ = ⊤ := by
      rw [LinearMap.range_eq_top]
      have ⟨i, hi⟩ : ∃ i : Fin 3, u i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hu (funext hall)
      intro c
      refine ⟨Pi.single i (c / u i), ?_⟩
      simp [φ, Pi.single_apply, mul_div_cancel₀ c hi]
    have hker : Module.finrank K (LinearMap.ker φ) = 2 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker φ
      rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrn
      omega
    -- Map `ker φ` into `Fin 3 × Fin 3 → K` by `ψ(a)(i, j) = a i * v j`
    let ψ : (Fin 3 → K) →ₗ[K] (Fin 3 × Fin 3 → K) :=
      { toFun := fun a p ↦ a p.1 * v p.2
        map_add' := fun a b ↦ by ext p; simp [add_mul]
        map_smul' := fun c a ↦ by ext p; simp [mul_assoc] }
    have hsub : LinearMap.range (Matrix.toLin' (koszulM9 (rankOneTensor u v w))) ≤
        Submodule.map ψ (LinearMap.ker φ) := by
      rintro y ⟨x, rfl⟩
      refine ⟨crossMat u *ᵥ (fun j ↦ ∑ b : Fin 3, w b * x (j, b)), ?_, ?_⟩
      · exact crossMat_dot_left u _
      · ext ⟨i, a⟩
        rw [Matrix.toLin'_apply]
        simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec,
          dotProduct, koszulM9_rankOne, Fintype.sum_prod_type, Fin.sum_univ_three]
        ring
    calc
      Module.finrank K (LinearMap.range (Matrix.toLin' (koszulM9 (rankOneTensor u v w))))
          ≤ Module.finrank K (Submodule.map ψ (LinearMap.ker φ)) := Submodule.finrank_mono hsub
      _ ≤ Module.finrank K (LinearMap.ker φ) := Submodule.finrank_map_le ψ (LinearMap.ker φ)
      _ = 2 := hker

/-- For any ordinary rank-1 tensor `u ⊗ v ⊗ w`, `rank(aronholdM8 (u ⊗ v ⊗ w)) ≤ 2` over any field. -/
theorem aronholdM8_rankOne_rank_le_two {K : Type*} [Field K] (u v w : Fin 3 → K) :
    Module.finrank K (LinearMap.range (Matrix.toLin' (aronholdM8 (rankOneTensor u v w)))) ≤ 2 := by
  have hfac :
      Matrix.toLin' (aronholdM8 (rankOneTensor u v w)) =
        (Matrix.toLin' (sl3BasisMat (R := K))ᵀ).comp
          ((Matrix.toLin' (koszulM9 (rankOneTensor u v w))).comp
            (Matrix.toLin' (sl3BasisMat (R := K)))) := by
    simp [aronholdM8, Matrix.toLin'_mul, LinearMap.comp_assoc]
  rw [hfac]
  have h1 :
      LinearMap.range
          ((Matrix.toLin' (sl3BasisMat (R := K))ᵀ).comp
            ((Matrix.toLin' (koszulM9 (rankOneTensor u v w))).comp
              (Matrix.toLin' (sl3BasisMat (R := K))))) ≤
        Submodule.map (Matrix.toLin' (sl3BasisMat (R := K))ᵀ)
          (LinearMap.range (Matrix.toLin' (koszulM9 (rankOneTensor u v w)))) := by
    rintro y ⟨x, rfl⟩
    exact ⟨_, ⟨_, rfl⟩, rfl⟩
  calc
    Module.finrank K _
        ≤ Module.finrank K
            (Submodule.map (Matrix.toLin' (sl3BasisMat (R := K))ᵀ)
              (LinearMap.range (Matrix.toLin' (koszulM9 (rankOneTensor u v w))))) :=
          Submodule.finrank_mono h1
    _ ≤ Module.finrank K (LinearMap.range (Matrix.toLin' (koszulM9 (rankOneTensor u v w)))) :=
          Submodule.finrank_map_le _ _
    _ ≤ 2 := koszulM9_rankOne_rank_le_two u v w

/-- Any sum of `≤ 3` ordinary (not necessarily symmetric) rank-1 `3 × 3 × 3` tensors over any field
`K` satisfies `det(aronholdM8 T) = 0`. -/
theorem aronholdM8_det_eq_zero_of_rank_le_three {K : Type*} [Field K]
    (u₁ v₁ w₁ u₂ v₂ w₂ u₃ v₃ w₃ : Fin 3 → K) :
    Matrix.det (aronholdM8 (fun i j k ↦
      rankOneTensor u₁ v₁ w₁ i j k + rankOneTensor u₂ v₂ w₂ i j k +
        rankOneTensor u₃ v₃ w₃ i j k)) = 0 := by
  set M₁ := aronholdM8 (rankOneTensor u₁ v₁ w₁)
  set M₂ := aronholdM8 (rankOneTensor u₂ v₂ w₂)
  set M₃ := aronholdM8 (rankOneTensor u₃ v₃ w₃)
  have hsum :
      aronholdM8 (fun i j k ↦
        rankOneTensor u₁ v₁ w₁ i j k + rankOneTensor u₂ v₂ w₂ i j k +
          rankOneTensor u₃ v₃ w₃ i j k) = M₁ + M₂ + M₃ := by
    rw [aronholdM8_add, aronholdM8_add]
  rw [hsum]
  have hsub :
      LinearMap.range (Matrix.toLin' (M₁ + M₂ + M₃)) ≤
        (LinearMap.range (Matrix.toLin' M₁) ⊔ LinearMap.range (Matrix.toLin' M₂)) ⊔
          LinearMap.range (Matrix.toLin' M₃) := by
    rintro y ⟨x, rfl⟩
    simp only [map_add, LinearMap.add_apply]
    exact Submodule.add_mem_sup
      (Submodule.add_mem_sup (LinearMap.mem_range_self _ x) (LinearMap.mem_range_self _ x))
      (LinearMap.mem_range_self _ x)
  have hle6 : Module.finrank K (LinearMap.range (Matrix.toLin' (M₁ + M₂ + M₃))) ≤ 6 := by
    have h1 : Module.finrank K (LinearMap.range (Matrix.toLin' M₁)) ≤ 2 :=
      aronholdM8_rankOne_rank_le_two u₁ v₁ w₁
    have h2 : Module.finrank K (LinearMap.range (Matrix.toLin' M₂)) ≤ 2 :=
      aronholdM8_rankOne_rank_le_two u₂ v₂ w₂
    have h3 : Module.finrank K (LinearMap.range (Matrix.toLin' M₃)) ≤ 2 :=
      aronholdM8_rankOne_rank_le_two u₃ v₃ w₃
    have ha := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (Matrix.toLin' M₁))
      (LinearMap.range (Matrix.toLin' M₂))
    have hb := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range (Matrix.toLin' M₁) ⊔ LinearMap.range (Matrix.toLin' M₂))
      (LinearMap.range (Matrix.toLin' M₃))
    have hm := Submodule.finrank_mono hsub
    omega
  by_contra hdet
  have hu : IsUnit (Matrix.det (M₁ + M₂ + M₃)) := isUnit_iff_ne_zero.mpr hdet
  have hsurj : Function.Surjective (Matrix.toLin' (M₁ + M₂ + M₃)) := by
    intro y
    refine ⟨(M₁ + M₂ + M₃)⁻¹ *ᵥ y, ?_⟩
    rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  have htop : LinearMap.range (Matrix.toLin' (M₁ + M₂ + M₃)) = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  rw [htop, finrank_top, Module.finrank_fin_fun] at hle6
  omega

/-- Set of `3 × 3 × 3` real tensors of ordinary real rank at most `3`. -/
def OrdinaryRealRankLe3 : Set (Tensor3 ℝ) :=
  {T | ∃ u₁ v₁ w₁ u₂ v₂ w₂ u₃ v₃ w₃ : Fin 3 → ℝ,
    T = fun i j k ↦
      rankOneTensor u₁ v₁ w₁ i j k + rankOneTensor u₂ v₂ w₂ i j k +
        rankOneTensor u₃ v₃ w₃ i j k}

/-- Ordinary real border rank at most `3`: membership in the Euclidean closure of
`OrdinaryRealRankLe3`. -/
def OrdinaryRealBorderRankLe3 (T : Tensor3 ℝ) : Prop :=
  T ∈ closure OrdinaryRealRankLe3

/-- Continuity of `T ↦ det (aronholdM8 T)` on `Tensor3 ℝ`. -/
lemma continuous_det_aronholdM8 :
    Continuous (fun T : Tensor3 ℝ ↦ Matrix.det (aronholdM8 T)) := by
  have hK : Continuous (fun T : Tensor3 ℝ ↦ koszulM9 T) := by
    refine continuous_pi fun p ↦ continuous_pi fun q ↦ ?_
    change Continuous (fun T : Tensor3 ℝ ↦
      ∑ k : Fin 3, (leviCivita p.1 q.1 k : ℝ) * T k p.2 q.2)
    fun_prop
  have hM : Continuous (fun T : Tensor3 ℝ ↦ aronholdM8 T) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    change Continuous (fun T : Tensor3 ℝ ↦
      ∑ q : Fin 3 × Fin 3, (∑ p : Fin 3 × Fin 3,
        (sl3BasisMat (R := ℝ))ᵀ i p * koszulM9 T p q) * sl3BasisMat (R := ℝ) q j)
    fun_prop
  exact hM.matrix_det

/-- Topological border-rank obstruction: any real `3 × 3 × 3` tensor with `det(aronholdM8 T) ≠ 0`
has ordinary real border rank strictly greater than `3`. -/
theorem not_borderRankLe3_of_aronhold_det_ne_zero (T : Tensor3 ℝ)
    (hdet : Matrix.det (aronholdM8 T) ≠ 0) :
    ¬ OrdinaryRealBorderRankLe3 T := by
  intro hmem
  have hclosed : IsClosed {S : Tensor3 ℝ | Matrix.det (aronholdM8 S) = 0} :=
    isClosed_eq continuous_det_aronholdM8 continuous_const
  have hsub : OrdinaryRealRankLe3 ⊆ {S : Tensor3 ℝ | Matrix.det (aronholdM8 S) = 0} := by
    rintro S ⟨u₁, v₁, w₁, u₂, v₂, w₂, u₃, v₃, w₃, rfl⟩
    exact aronholdM8_det_eq_zero_of_rank_le_three u₁ v₁ w₁ u₂ v₂ w₂ u₃ v₃ w₃
  have hzero : Matrix.det (aronholdM8 T) = 0 :=
    closure_minimal hsub hclosed hmem
  exact hdet hzero

/-- Helper: if `M * N = c • 1` over a field `K` and `c ≠ 0`, then `det M ≠ 0`. -/
lemma det_ne_zero_of_mul_eq_smul_one {K : Type*} [Field K] {n : ℕ}
    (M N : Matrix (Fin n) (Fin n) K) (c : K) (hMN : M * N = c • (1 : Matrix (Fin n) (Fin n) K))
    (hc : c ≠ 0) : Matrix.det M ≠ 0 := by
  intro h0
  have h := congr_arg Matrix.det hMN
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one,
    Fintype.card_fin] at h
  exact pow_ne_zero n hc h.symm

/-! ### Exact Contraction Cubic Tensors (6× scaled to clear denominators) & Pfaffian Adjugates -/

/-- Fast O(1)-indexed 8-vector helper for `8 × 8` matrix definitions. -/
def vec8 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 : α) : Fin 8 → α
  | ⟨0, _⟩ => a0
  | ⟨1, _⟩ => a1
  | ⟨2, _⟩ => a2
  | ⟨3, _⟩ => a3
  | ⟨4, _⟩ => a4
  | ⟨5, _⟩ => a5
  | ⟨6, _⟩ => a6
  | ⟨7, _⟩ => a7

@[simp] lemma vec8_mk0 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 : α) (h : 0 < 8) :
    vec8 a0 a1 a2 a3 a4 a5 a6 a7 ⟨0, h⟩ = a0 := rfl
@[simp] lemma vec8_mk1 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 : α) (h : 1 < 8) :
    vec8 a0 a1 a2 a3 a4 a5 a6 a7 ⟨1, h⟩ = a1 := rfl
@[simp] lemma vec8_mk2 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 : α) (h : 2 < 8) :
    vec8 a0 a1 a2 a3 a4 a5 a6 a7 ⟨2, h⟩ = a2 := rfl
@[simp] lemma vec8_mk3 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 : α) (h : 3 < 8) :
    vec8 a0 a1 a2 a3 a4 a5 a6 a7 ⟨3, h⟩ = a3 := rfl
@[simp] lemma vec8_mk4 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 : α) (h : 4 < 8) :
    vec8 a0 a1 a2 a3 a4 a5 a6 a7 ⟨4, h⟩ = a4 := rfl
@[simp] lemma vec8_mk5 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 : α) (h : 5 < 8) :
    vec8 a0 a1 a2 a3 a4 a5 a6 a7 ⟨5, h⟩ = a5 := rfl
@[simp] lemma vec8_mk6 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 : α) (h : 6 < 8) :
    vec8 a0 a1 a2 a3 a4 a5 a6 a7 ⟨6, h⟩ = a6 := rfl
@[simp] lemma vec8_mk7 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 : α) (h : 7 < 8) :
    vec8 a0 a1 a2 a3 a4 a5 a6 a7 ⟨7, h⟩ = a7 := rfl
@[simp] lemma vec8_0 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 : α) : vec8 a0 a1 a2 a3 a4 a5 a6 a7 0 = a0 := rfl
@[simp] lemma vec8_1 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 : α) : vec8 a0 a1 a2 a3 a4 a5 a6 a7 1 = a1 := rfl
@[simp] lemma vec8_2 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 : α) : vec8 a0 a1 a2 a3 a4 a5 a6 a7 2 = a2 := rfl
@[simp] lemma vec8_3 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 : α) : vec8 a0 a1 a2 a3 a4 a5 a6 a7 3 = a3 := rfl
@[simp] lemma vec8_4 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 : α) : vec8 a0 a1 a2 a3 a4 a5 a6 a7 4 = a4 := rfl
@[simp] lemma vec8_5 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 : α) : vec8 a0 a1 a2 a3 a4 a5 a6 a7 5 = a5 := rfl
@[simp] lemma vec8_6 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 : α) : vec8 a0 a1 a2 a3 a4 a5 a6 a7 6 = a6 := rfl
@[simp] lemma vec8_7 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 : α) : vec8 a0 a1 a2 a3 a4 a5 a6 a7 7 = a7 := rfl

/-- Exact scaled symmetric tensor (`6 ×` usual normalization, i.e., `∂_i ∂_j ∂_k F`) of a ternary
cubic given by its 10 monomial coefficients. -/
def symCubicTensor6 {R : Type*} [CommRing R]
    (c300 c210 c201 c120 c111 c102 c030 c021 c012 c003 : R) : Tensor3 R :=
  vec3
    (vec3 (vec3 (6 * c300) (2 * c210) (2 * c201))
          (vec3 (2 * c210) (2 * c120) c111)
          (vec3 (2 * c201) c111 (2 * c102)))
    (vec3 (vec3 (2 * c210) (2 * c120) c111)
          (vec3 (2 * c120) (6 * c030) (2 * c021))
          (vec3 c111 (2 * c021) (2 * c012)))
    (vec3 (vec3 (2 * c201) c111 (2 * c102))
          (vec3 c111 (2 * c021) (2 * c012))
          (vec3 (2 * c102) (2 * c012) (6 * c003)))

/-- Contraction cubic of II.3b: `Re((u+iv)(x+iy)^3 + (a+ib)(x+iy)^2 z)`. -/
def tensorII3b {R : Type*} [CommRing R] (u v a b : R) : Tensor3 R :=
  symCubicTensor6 u (-3 * v) a (-3 * u) (-2 * b) 0 v (-a) 0 0

/-- Contraction cubic of II.2b: `Re((u+iv)(x+iy)^3) + d1 z^3 + d2 x z^2`. -/
def tensorII2b {R : Type*} [CommRing R] (u v d1 d2 : R) : Tensor3 R :=
  symCubicTensor6 u (-3 * v) 0 (-3 * u) 0 d2 v 0 0 d1

/-- Contraction cubic of II.2a: `Re((u+iv)(x+iy)^3) + d1 z^3 + d2 (x+z)^3`. -/
def tensorII2a {R : Type*} [CommRing R] (u v d1 d2 : R) : Tensor3 R :=
  symCubicTensor6 (u + d2) (-3 * v) (3 * d2) (-3 * u) 0 (3 * d2) v 0 0 (d1 + d2)

/-- Contraction cubic of II.3a: `Re((u+iv)(x+iy)^3) + Re((a+ib)(x+iz)^3)`. -/
def tensorII3a {R : Type*} [CommRing R] (u v a b : R) : Tensor3 R :=
  symCubicTensor6 (u + a) (-3 * v) (-3 * b) (-3 * u) 0 (-3 * a) v 0 0 b

/-- Exact integer Pfaffian adjugate for II.3b satisfying `aronholdM8 * N = 6(a^2+b^2)^2 • 1`. -/
def adjII3b {R : Type*} [CommRing R] (u v a b : R) : Matrix (Fin 8) (Fin 8) R :=
  vec8
    (vec8 0 (a^2*b + b^3) (a^3 + a*b^2) (-3*a^2*v + 6*a*b*u + 3*b^2*v) (3*a^2*u + 6*a*b*v - 3*b^2*u) (-2*a^3 - 2*a*b^2) 0 0)
    (vec8 (-a^2*b - b^3) 0 (-a^3 - a*b^2) (-6*a^2*v + 12*a*b*u + 6*b^2*v) (6*a^2*u + 12*a*b*v - 6*b^2*u) (-a^3 - a*b^2) 0 0)
    (vec8 (-a^3 - a*b^2) (a^3 + a*b^2) 0 (9*a^2*u + 18*a*b*v - 9*b^2*u) (9*a^2*v - 18*a*b*u - 9*b^2*v) (3*a^2*b + 3*b^3) 0 0)
    (vec8 (3*a^2*v - 6*a*b*u - 3*b^2*v) (6*a^2*v - 12*a*b*u - 6*b^2*v) (-9*a^2*u - 18*a*b*v + 9*b^2*u) 0 0 (9*a^2*u + 18*a*b*v - 9*b^2*u) (-3*a^2*b - 3*b^3) (-3*a^3 - 3*a*b^2))
    (vec8 (-3*a^2*u - 6*a*b*v + 3*b^2*u) (-6*a^2*u - 12*a*b*v + 6*b^2*u) (-9*a^2*v + 18*a*b*u + 9*b^2*v) 0 0 (9*a^2*v - 18*a*b*u - 9*b^2*v) (-3*a^3 - 3*a*b^2) (3*a^2*b + 3*b^3))
    (vec8 (2*a^3 + 2*a*b^2) (a^3 + a*b^2) (-3*a^2*b - 3*b^3) (-9*a^2*u - 18*a*b*v + 9*b^2*u) (-9*a^2*v + 18*a*b*u + 9*b^2*v) 0 0 0)
    (vec8 0 0 0 (3*a^2*b + 3*b^3) (3*a^3 + 3*a*b^2) 0 0 0)
    (vec8 0 0 0 (3*a^3 + 3*a*b^2) (-3*a^2*b - 3*b^3) 0 0 0)

/-- Exact integer Pfaffian adjugate for II.2b satisfying `aronholdM8 * N = 18 d2^2 (u^2+v^2) • 1`. -/
def adjII2b {R : Type*} [CommRing R] (u v d1 d2 : R) : Matrix (Fin 8) (Fin 8) R :=
  vec8
    (vec8 0 0 (-9*d1*u^2 - 9*d1*v^2) 0 (-3*d2*u^2 - 3*d2*v^2) (9*d1*u^2 + 9*d1*v^2) (-d2^2*v) (-d2^2*u))
    (vec8 0 0 (-18*d1*u^2 - 18*d1*v^2) 0 (-6*d2*u^2 - 6*d2*v^2) (18*d1*u^2 + 18*d1*v^2) (d2^2*v) (d2^2*u))
    (vec8 (9*d1*u^2 + 9*d1*v^2) (18*d1*u^2 + 18*d1*v^2) 0 (-9*d2*u^2 - 9*d2*v^2) 0 0 (-3*d2^2*u) (3*d2^2*v))
    (vec8 0 0 (9*d2*u^2 + 9*d2*v^2) 0 0 (-9*d2*u^2 - 9*d2*v^2) 0 0)
    (vec8 (3*d2*u^2 + 3*d2*v^2) (6*d2*u^2 + 6*d2*v^2) 0 0 0 0 0 0)
    (vec8 (-9*d1*u^2 - 9*d1*v^2) (-18*d1*u^2 - 18*d1*v^2) 0 (9*d2*u^2 + 9*d2*v^2) 0 0 0 0)
    (vec8 (d2^2*v) (-d2^2*v) (3*d2^2*u) 0 0 0 0 0)
    (vec8 (d2^2*u) (-d2^2*u) (-3*d2^2*v) 0 0 0 0 0)

/-- Exact integer Pfaffian adjugate for II.2a satisfying `aronholdM8 * N = 18 d1 d2 (u^2+v^2) • 1`. -/
def adjII2a {R : Type*} [CommRing R] (u v d1 d2 : R) : Matrix (Fin 8) (Fin 8) R :=
  vec8
    (vec8 0 (-d1*d2*v) (d1*d2*u + d1*u^2 + d1*v^2 + d2*u^2 + d2*v^2) 0 (d2*u^2 + d2*v^2) (-d1*u^2 - d1*v^2 - d2*u^2 - d2*v^2) (-d1*d2*v) (-d1*d2*u))
    (vec8 (d1*d2*v) 0 (2*d1*d2*u + 2*d1*u^2 + 2*d1*v^2 + 2*d2*u^2 + 2*d2*v^2) 0 (2*d2*u^2 + 2*d2*v^2) (-2*d1*u^2 - 2*d1*v^2 - 2*d2*u^2 - 2*d2*v^2) (d1*d2*v) (d1*d2*u))
    (vec8 (-d1*d2*u - d1*u^2 - d1*v^2 - d2*u^2 - d2*v^2) (-2*d1*d2*u - 2*d1*u^2 - 2*d1*v^2 - 2*d2*u^2 - 2*d2*v^2) 0 (3*d2*u^2 + 3*d2*v^2) 0 0 (-3*d1*d2*u) (3*d1*d2*v))
    (vec8 0 0 (-3*d2*u^2 - 3*d2*v^2) 0 (-3*d2*u^2 - 3*d2*v^2) (3*d2*u^2 + 3*d2*v^2) 0 0)
    (vec8 (-d2*u^2 - d2*v^2) (-2*d2*u^2 - 2*d2*v^2) 0 (3*d2*u^2 + 3*d2*v^2) 0 0 0 0)
    (vec8 (d1*u^2 + d1*v^2 + d2*u^2 + d2*v^2) (2*d1*u^2 + 2*d1*v^2 + 2*d2*u^2 + 2*d2*v^2) 0 (-3*d2*u^2 - 3*d2*v^2) 0 0 0 0)
    (vec8 (d1*d2*v) (-d1*d2*v) (3*d1*d2*u) 0 0 0 0 0)
    (vec8 (d1*d2*u) (-d1*d2*u) (-3*d1*d2*v) 0 0 0 0 0)

/-- Exact integer Pfaffian adjugate for II.3a satisfying `aronholdM8 * N = 18(a^2+b^2)(u^2+v^2) • 1`. -/
def adjII3a {R : Type*} [CommRing R] (u v a b : R) : Matrix (Fin 8) (Fin 8) R :=
  vec8
    (vec8 0 0 (-b*u^2 - b*v^2) (a^2*v + b^2*v) (a*u^2 + a*v^2) (b*u^2 + b*v^2) (-a^2*v - b^2*v) (-a^2*u - b^2*u))
    (vec8 0 0 (-2*b*u^2 - 2*b*v^2) (-a^2*v - b^2*v) (2*a*u^2 + 2*a*v^2) (2*b*u^2 + 2*b*v^2) (a^2*v + b^2*v) (a^2*u + b^2*u))
    (vec8 (b*u^2 + b*v^2) (2*b*u^2 + 2*b*v^2) 0 (3*a^2*u + 3*a*u^2 + 3*a*v^2 + 3*b^2*u) 0 0 (-3*a^2*u - 3*b^2*u) (3*a^2*v + 3*b^2*v))
    (vec8 (-a^2*v - b^2*v) (a^2*v + b^2*v) (-3*a^2*u - 3*a*u^2 - 3*a*v^2 - 3*b^2*u) 0 (-3*b*u^2 - 3*b*v^2) (3*a*u^2 + 3*a*v^2) 0 0)
    (vec8 (-a*u^2 - a*v^2) (-2*a*u^2 - 2*a*v^2) 0 (3*b*u^2 + 3*b*v^2) 0 0 0 0)
    (vec8 (-b*u^2 - b*v^2) (-2*b*u^2 - 2*b*v^2) 0 (-3*a*u^2 - 3*a*v^2) 0 0 0 0)
    (vec8 (a^2*v + b^2*v) (-a^2*v - b^2*v) (3*a^2*u + 3*b^2*u) 0 0 0 0 0)
    (vec8 (a^2*u + b^2*u) (-a^2*u - b^2*u) (-3*a^2*v - 3*b^2*v) 0 0 0 0 0)

/-- Sparse contraction of a `9 × 9` matrix with `sl3BasisMat` on the right. -/
private def sl3Right {R : Type*} [CommRing R]
    (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) R) (p : Fin 3 × Fin 3) : Fin 8 → R :=
  vec8 (M p (0, 0) - M p (1, 1)) (M p (1, 1) - M p (2, 2))
       (M p (0, 1)) (M p (0, 2)) (M p (1, 2)) (M p (1, 0)) (M p (2, 0)) (M p (2, 1))

private lemma mul_sl3BasisMat_apply {R : Type*} [CommRing R]
    (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) R) (p : Fin 3 × Fin 3) (j : Fin 8) :
    (M * sl3BasisMat (R := R)) p j = sl3Right M p j := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three]
  fin_cases j <;> simp [sl3BasisMat, sl3Right] <;> ring

private lemma aronholdM8_sparse_apply {R : Type*} [CommRing R] (T : Tensor3 R) (i j : Fin 8) :
    aronholdM8 T i j =
      vec8
        (sl3Right (koszulM9 T) (0, 0) j - sl3Right (koszulM9 T) (1, 1) j)
        (sl3Right (koszulM9 T) (1, 1) j - sl3Right (koszulM9 T) (2, 2) j)
        (sl3Right (koszulM9 T) (0, 1) j)
        (sl3Right (koszulM9 T) (0, 2) j)
        (sl3Right (koszulM9 T) (1, 2) j)
        (sl3Right (koszulM9 T) (1, 0) j)
        (sl3Right (koszulM9 T) (2, 0) j)
        (sl3Right (koszulM9 T) (2, 1) j) i := by
  rw [aronholdM8, Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, Matrix.transpose_apply, mul_sl3BasisMat_apply]
  fin_cases i <;> simp [sl3BasisMat] <;> ring

/-- Explicit closed-form `8 × 8` Aronhold matrix of a general ternary cubic. -/
def symCubicAronholdMat {R : Type*} [CommRing R]
    (c300 c210 c201 c120 c111 c102 c030 c021 c012 c003 : R) : Matrix (Fin 8) (Fin 8) R :=
  vec8
    (vec8 0 (3*c111) (2*c021) (2*c012) (2*c102) (2*c201) (-4*c210) (-4*c120))
    (vec8 (-3*c111) 0 (-4*c021) (-4*c012) (2*c102) (2*c201) (2*c210) (2*c120))
    (vec8 (-2*c021) (4*c021) 0 0 (2*c012) c111 (-2*c120) (-6*c030))
    (vec8 (-2*c012) (4*c012) 0 0 (6*c003) (2*c102) (-c111) (-2*c021))
    (vec8 (-2*c102) (-2*c102) (-2*c012) (-6*c003) 0 0 (2*c201) c111)
    (vec8 (-2*c201) (-2*c201) (-c111) (-2*c102) 0 0 (6*c300) (2*c210))
    (vec8 (4*c210) (-2*c210) (2*c120) c111 (-2*c201) (-6*c300) 0 0)
    (vec8 (4*c120) (-2*c120) (6*c030) (2*c021) (-c111) (-2*c210) 0 0)

private lemma sum_fin3_mk {M : Type*} [AddCommMonoid M] (f : Fin 3 → M) :
    ∑ k : Fin 3, f k = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ := by
  rw [Fin.sum_univ_three]; rfl

private lemma sum_fin8_mk {M : Type*} [AddCommMonoid M] (f : Fin 8 → M) :
    ∑ k : Fin 8, f k =
      f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ +
      f ⟨4, by decide⟩ + f ⟨5, by decide⟩ + f ⟨6, by decide⟩ + f ⟨7, by decide⟩ := by
  rw [Fin.sum_univ_eight]; rfl

/-- Closed-form evaluation of `aronholdM8 (symCubicTensor6 ...)` in the 10 cubic coefficients. -/
lemma aronholdM8_symCubicTensor6 {R : Type*} [CommRing R]
    (c300 c210 c201 c120 c111 c102 c030 c021 c012 c003 : R) :
    aronholdM8 (symCubicTensor6 c300 c210 c201 c120 c111 c102 c030 c021 c012 c003) =
      symCubicAronholdMat c300 c210 c201 c120 c111 c102 c030 c021 c012 c003 := by
  ext i j
  rw [aronholdM8_sparse_apply]
  fin_cases i <;> fin_cases j <;>
    (simp only [symCubicAronholdMat,
       vec8_mk0, vec8_mk1, vec8_mk2, vec8_mk3, vec8_mk4, vec8_mk5, vec8_mk6, vec8_mk7];
     simp only [sl3Right,
       vec8_mk0, vec8_mk1, vec8_mk2, vec8_mk3, vec8_mk4, vec8_mk5, vec8_mk6, vec8_mk7];
     simp only [koszulM9, symCubicTensor6, leviCivita, sum_fin3_mk,
       vec3_mk0, vec3_mk1, vec3_mk2, vec3_zero, vec3_one, vec3_two,
       Int.cast_zero, Int.cast_one, Int.cast_neg, zero_mul, one_mul, neg_mul, add_zero, zero_add])
  all_goals ring

theorem aronhold_mul_adjII3b {R : Type*} [CommRing R] (u v a b : R) :
    aronholdM8 (tensorII3b u v a b) * adjII3b u v a b =
      (6 * (a ^ 2 + b ^ 2) ^ 2) • (1 : Matrix (Fin 8) (Fin 8) R) := by
  rw [tensorII3b, aronholdM8_symCubicTensor6]
  ext i j
  rw [Matrix.mul_apply, sum_fin8_mk, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    (simp only [symCubicAronholdMat, adjII3b,
       vec8_mk0, vec8_mk1, vec8_mk2, vec8_mk3, vec8_mk4, vec8_mk5, vec8_mk6, vec8_mk7,
       Fin.mk.injEq, Nat.reduceEqDiff, ite_true, ite_false];
     ring)

theorem aronhold_mul_adjII2b {R : Type*} [CommRing R] (u v d1 d2 : R) :
    aronholdM8 (tensorII2b u v d1 d2) * adjII2b u v d1 d2 =
      (18 * d2 ^ 2 * (u ^ 2 + v ^ 2)) • (1 : Matrix (Fin 8) (Fin 8) R) := by
  rw [tensorII2b, aronholdM8_symCubicTensor6]
  ext i j
  rw [Matrix.mul_apply, sum_fin8_mk, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    (simp only [symCubicAronholdMat, adjII2b,
       vec8_mk0, vec8_mk1, vec8_mk2, vec8_mk3, vec8_mk4, vec8_mk5, vec8_mk6, vec8_mk7,
       Fin.mk.injEq, Nat.reduceEqDiff, ite_true, ite_false];
     ring)

theorem aronhold_mul_adjII2a {R : Type*} [CommRing R] (u v d1 d2 : R) :
    aronholdM8 (tensorII2a u v d1 d2) * adjII2a u v d1 d2 =
      (18 * d1 * d2 * (u ^ 2 + v ^ 2)) • (1 : Matrix (Fin 8) (Fin 8) R) := by
  rw [tensorII2a, aronholdM8_symCubicTensor6]
  ext i j
  rw [Matrix.mul_apply, sum_fin8_mk, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    (simp only [symCubicAronholdMat, adjII2a,
       vec8_mk0, vec8_mk1, vec8_mk2, vec8_mk3, vec8_mk4, vec8_mk5, vec8_mk6, vec8_mk7,
       Fin.mk.injEq, Nat.reduceEqDiff, ite_true, ite_false];
     ring)

theorem aronhold_mul_adjII3a {R : Type*} [CommRing R] (u v a b : R) :
    aronholdM8 (tensorII3a u v a b) * adjII3a u v a b =
      (18 * (a ^ 2 + b ^ 2) * (u ^ 2 + v ^ 2)) • (1 : Matrix (Fin 8) (Fin 8) R) := by
  rw [tensorII3a, aronholdM8_symCubicTensor6]
  ext i j
  rw [Matrix.mul_apply, sum_fin8_mk, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    (simp only [symCubicAronholdMat, adjII3a,
       vec8_mk0, vec8_mk1, vec8_mk2, vec8_mk3, vec8_mk4, vec8_mk5, vec8_mk6, vec8_mk7,
       Fin.mk.injEq, Nat.reduceEqDiff, ite_true, ite_false];
     ring)

/-- End-to-end real border-rank `> 3` obstruction for II.3b contractions. -/
theorem aronhold_II3b_borderRank_gt_three (u v a b : ℝ) (hab : a ^ 2 + b ^ 2 ≠ 0) :
    ¬ OrdinaryRealBorderRankLe3 (tensorII3b u v a b) := by
  apply not_borderRankLe3_of_aronhold_det_ne_zero
  exact det_ne_zero_of_mul_eq_smul_one _ (adjII3b u v a b) _ (aronhold_mul_adjII3b u v a b)
    (by positivity)

/-- End-to-end real border-rank `> 3` obstruction for II.2b contractions. -/
theorem aronhold_II2b_borderRank_gt_three (u v d1 d2 : ℝ)
    (huv : u ^ 2 + v ^ 2 ≠ 0) (hd2 : d2 ≠ 0) :
    ¬ OrdinaryRealBorderRankLe3 (tensorII2b u v d1 d2) := by
  apply not_borderRankLe3_of_aronhold_det_ne_zero
  refine det_ne_zero_of_mul_eq_smul_one _ (adjII2b u v d1 d2) _ (aronhold_mul_adjII2b u v d1 d2) ?_
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hd2)) huv

/-- End-to-end real border-rank `> 3` obstruction for II.2a contractions. -/
theorem aronhold_II2a_borderRank_gt_three (u v d1 d2 : ℝ)
    (huv : u ^ 2 + v ^ 2 ≠ 0) (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0) :
    ¬ OrdinaryRealBorderRankLe3 (tensorII2a u v d1 d2) := by
  apply not_borderRankLe3_of_aronhold_det_ne_zero
  refine det_ne_zero_of_mul_eq_smul_one _ (adjII2a u v d1 d2) _ (aronhold_mul_adjII2a u v d1 d2) ?_
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hd1) hd2) huv

/-- End-to-end real border-rank `> 3` obstruction for II.3a contractions. -/
theorem aronhold_II3a_borderRank_gt_three (u v a b : ℝ)
    (hab : a ^ 2 + b ^ 2 ≠ 0) (huv : u ^ 2 + v ^ 2 ≠ 0) :
    ¬ OrdinaryRealBorderRankLe3 (tensorII3a u v a b) := by
  apply not_borderRankLe3_of_aronhold_det_ne_zero
  refine det_ne_zero_of_mul_eq_smul_one _ (adjII3a u v a b) _ (aronhold_mul_adjII3a u v a b) ?_
  exact mul_ne_zero (mul_ne_zero (by norm_num) hab) huv

/-! ## Section 3: Real-Splitting Obstruction for Cubic Hessians -/

/-- The real binary quadratic form `x^2 + y^2` does not factor as a product of two real linear
forms (used to rule out boundary contractions of II.2a/II.2b whose Hessian has a factor `x^2+y^2`). -/
theorem sum_sq_not_real_product :
    ¬ ∃ a b c d : ℝ, ∀ x y : ℝ, x ^ 2 + y ^ 2 = (a * x + b * y) * (c * x + d * y) := by
  rintro ⟨a, b, c, d, h⟩
  have h10 := h 1 0
  have h01 := h 0 1
  have h11 := h 1 1
  have h1m := h 1 (-1)
  nlinarith [sq_nonneg (a * d - b * c)]

/-- The real binary cubic `c * x * (x^2 + y^2)` with `c ≠ 0` cannot split into three real linear
forms over `ℝ`. -/
theorem cubic_x_mul_sum_sq_not_real_split (K : ℝ) (hK : K ≠ 0) :
    ¬ ∃ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ, ∀ x y : ℝ,
      K * x * (x ^ 2 + y ^ 2) = (a₁ * x + b₁ * y) * (a₂ * x + b₂ * y) * (a₃ * x + b₃ * y) := by
  rintro ⟨a₁, b₁, a₂, b₂, a₃, b₃, h⟩
  -- Evaluating at `(0, 1)` forces `b₁ * b₂ * b₃ = 0`, so at least one `b_i = 0`.
  have h01 : b₁ * b₂ * b₃ = 0 := by
    have := h 0 1
    simp only [mul_zero, zero_mul, zero_add] at this
    linarith
  -- Helper: if `b_i = 0`, cancel `x` (for `x ≠ 0`) to get `K (x^2 + y^2) = a_i * (L_j * L_k)`
  have cancel_one : ∀ (ai aj bj ak bk : ℝ),
      (∀ x y : ℝ, K * x * (x ^ 2 + y ^ 2) = (ai * x) * (aj * x + bj * y) * (ak * x + bk * y)) →
      False := by
    intro ai aj bj ak bk h'
    have h10 := h' 1 0
    have h11 := h' 1 1
    have h1m := h' 1 (-1)
    have h12 := h' 1 2
    have h1m2 := h' 1 (-2)
    -- From x = 1, y = 0, 1, -1, 2, -2: polynomial in y has K + K y^2 = ai * (aj + bj y)(ak + bk y)
    -- Matching y^0, y^1, y^2 coefficients: ai*aj*ak = K, ai*(aj*bk + bj*ak) = 0, ai*bj*bk = K
    have e0 : ai * aj * ak = K := by linarith
    have e2 : ai * bj * bk = K := by linarith
    have e1 : ai * (aj * bk + bj * ak) = 0 := by linarith
    have hsq : (ai * (aj * bk - bj * ak)) ^ 2 = -4 * K ^ 2 := by
      have : (ai * (aj * bk - bj * ak)) ^ 2 =
          (ai * (aj * bk + bj * ak)) ^ 2 - 4 * (ai * aj * ak) * (ai * bj * bk) := by ring
      rw [this, e1, e0, e2]
      ring
    nlinarith [sq_nonneg (ai * (aj * bk - bj * ak)), sq_pos_of_ne_zero hK]
  rcases mul_eq_zero.mp h01 with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · exact cancel_one a₁ a₂ b₂ a₃ b₃ fun x y ↦ by
        have := h x y; rw [h1] at this; linarith
    · exact cancel_one a₂ a₁ b₁ a₃ b₃ fun x y ↦ by
        have := h x y; rw [h2] at this; linarith
  · exact cancel_one a₃ a₁ b₁ a₂ b₂ fun x y ↦ by
      have := h x y; rw [h3] at this; linarith

/-! ## Section 4: Petersen Graph `KG(5, 2)` Non-2-Colorability & 2-Slot Obstruction -/

/-- Unordered pairs in `Fin 5`, represented canonically as `(a, b)` with `a < b`. -/
abbrev Pair5 := {p : Fin 5 × Fin 5 // p.1 < p.2}

/-- Two pairs in `Fin 5` are disjoint (adjacent in the Petersen graph `KG(5, 2)`). -/
def DisjointPair (p q : Pair5) : Prop :=
  p.1.1 ≠ q.1.1 ∧ p.1.1 ≠ q.1.2 ∧ p.1.2 ≠ q.1.1 ∧ p.1.2 ≠ q.1.2

/-- The Petersen graph `KG(5, 2)` admits no proper 2-coloring (witnessed by its 5-cycle). -/
theorem petersen_not_two_colorable :
    ¬ ∃ c : Pair5 → Bool, ∀ p q : Pair5, DisjointPair p q → c p ≠ c q := by
  rintro ⟨c, hc⟩
  let p₁ : Pair5 := ⟨(0, 1), by decide⟩
  let p₂ : Pair5 := ⟨(2, 3), by decide⟩
  let p₃ : Pair5 := ⟨(0, 4), by decide⟩
  let p₄ : Pair5 := ⟨(1, 2), by decide⟩
  let p₅ : Pair5 := ⟨(3, 4), by decide⟩
  have h12 : c p₁ ≠ c p₂ := hc p₁ p₂ ⟨by decide, by decide, by decide, by decide⟩
  have h23 : c p₂ ≠ c p₃ := hc p₂ p₃ ⟨by decide, by decide, by decide, by decide⟩
  have h34 : c p₃ ≠ c p₄ := hc p₃ p₄ ⟨by decide, by decide, by decide, by decide⟩
  have h45 : c p₄ ≠ c p₅ := hc p₄ p₅ ⟨by decide, by decide, by decide, by decide⟩
  have h51 : c p₅ ≠ c p₁ := hc p₅ p₁ ⟨by decide, by decide, by decide, by decide⟩
  cases h₁ : c p₁ <;> cases h₂ : c p₂ <;> cases h₃ : c p₃ <;>
    cases h₄ : c p₄ <;> cases h₅ : c p₅ <;> simp_all

/-- Exact 4-slot simultaneous 2-term-killing Petersen obstruction for II.2a, II.2b, II.3a at `d = 4`:
if every 2-term killer in slot `m ∈ Fin 4` belongs to `{∂_y, ∂_z}` (`Bool`), and killing disjoint
pairs in distinct slots cannot yield the same functional, then no such assignment exists. -/
theorem two_slot_petersen_obstruction
    (α : Fin 4 → Pair5 → Bool)
    (h : ∀ i j : Fin 4, i ≠ j → ∀ p q : Pair5, DisjointPair p q → α i p ≠ α j q) :
    False := by
  -- Every pair `p` is disjoint from at least one pair `q`; comparing slots `0, 1, 2` forces
  -- `α 0 p = α 1 p` for every `p`, reducing to a proper 2-coloring of `KG(5, 2)`.
  apply petersen_not_two_colorable
  refine ⟨α 0, fun p q hpq ↦ ?_⟩
  have h01 : α 0 p ≠ α 1 q := h 0 1 (by decide) p q hpq
  have h02 : α 0 p ≠ α 2 q := h 0 2 (by decide) p q hpq
  have h12 : α 1 p ≠ α 2 q := h 1 2 (by decide) p q hpq
  have h10 : α 1 p ≠ α 0 q := h 1 0 (by decide) p q hpq
  -- From `α 0 p ≠ α 2 q` and `α 1 p ≠ α 2 q` in `Bool`, we get `α 0 p = α 1 p`.
  have heq : α 0 p = α 1 p := by
    cases h0p : α 0 p <;> cases h1p : α 1 p <;> cases h2q : α 2 q <;> simp_all
  rw [heq]
  exact h10

/-! ## Section 5: II.3b (`d = 4`) 2-Slot Brahmagupta–Fibonacci & Scheme Elimination -/

/-- Exact Brahmagupta–Fibonacci identity proving `x₁ y₂ - y₁ x₂ = 0` and `x₁ x₂ + y₁ y₂ = 0`
have no real solution on `ℝP¹ × ℝP¹`. -/
theorem ii3b_brahmagupta_no_real_zero (x₁ y₁ x₂ y₂ : ℝ)
    (h1 : x₁ * y₂ - y₁ * x₂ = 0) (h2 : x₁ * x₂ + y₁ * y₂ = 0) :
    (x₁ = 0 ∧ y₁ = 0) ∨ (x₂ = 0 ∧ y₂ = 0) := by
  have hid : (x₁ ^ 2 + y₁ ^ 2) * (x₂ ^ 2 + y₂ ^ 2) = 0 := by
    have : (x₁ ^ 2 + y₁ ^ 2) * (x₂ ^ 2 + y₂ ^ 2) =
        (x₁ * y₂ - y₁ * x₂) ^ 2 + (x₁ * x₂ + y₁ * y₂) ^ 2 := by ring
    rw [this, h1, h2]
    ring
  rcases mul_eq_zero.mp hid with hL | hR
  · left
    exact ⟨by nlinarith, by nlinarith⟩
  · right
    exact ⟨by nlinarith, by nlinarith⟩

/-- Exact local-ring elimination identity for Case B of II.3b (`d = 4`): over any commutative ring
`R` (in particular the local Artinian ring `𝒪_{X,q}`), `x₁ z₂ - z₁ x₂ = 0` and `y₁ z₂ - z₁ y₂ = 0`
force `(x₁ y₂ - y₁ x₂) * z₁ = 0` and `(x₁ y₂ - y₁ x₂) * z₂ = 0`. -/
theorem ii3b_scheme_elimination {R : Type*} [CommRing R] (x₁ y₁ z₁ x₂ y₂ z₂ : R)
    (h1 : x₁ * z₂ - z₁ * x₂ = 0) (h2 : y₁ * z₂ - z₁ * y₂ = 0) :
    (x₁ * y₂ - y₁ * x₂) * z₁ = 0 ∧ (x₁ * y₂ - y₁ * x₂) * z₂ = 0 := by
  constructor
  · calc
      (x₁ * y₂ - y₁ * x₂) * z₁ = y₁ * (x₁ * z₂ - z₁ * x₂) - x₁ * (y₁ * z₂ - z₁ * y₂) := by ring
      _ = 0 := by rw [h1, h2]; ring
  · calc
      (x₁ * y₂ - y₁ * x₂) * z₂ = y₂ * (x₁ * z₂ - z₁ * x₂) - x₂ * (y₁ * z₂ - z₁ * y₂) := by ring
      _ = 0 := by rw [h1, h2]; ring

/-! ## Section 6: All-`m` Regular-Polygon Identity (`Q_3`) & All-`k` Macaulay Sperner Bound -/

/-- Exact all-`m` identity for the odd regular `(2m-1)`-gon real smoothing on `Q_3 = x^2 + y^2`:
multiplying `w^m - ε w̄^{m-1}` by `w^{m-1}` gives `w^{2m-1} - ε (w w̄)^{m-1}`. -/
theorem q3_regular_polygon_identity (w : ℂ) (ε : ℝ) (m : ℕ) (hm : 1 ≤ m) :
    (w ^ m - (ε : ℂ) * (starRingEnd ℂ w) ^ (m - 1)) * w ^ (m - 1) =
      w ^ (2 * m - 1) - (ε : ℂ) * (w * starRingEnd ℂ w) ^ (m - 1) := by
  have hexp : m + (m - 1) = 2 * m - 1 := by omega
  calc
    (w ^ m - (ε : ℂ) * (starRingEnd ℂ w) ^ (m - 1)) * w ^ (m - 1)
        = w ^ m * w ^ (m - 1) - (ε : ℂ) * ((starRingEnd ℂ w) ^ (m - 1) * w ^ (m - 1)) := by ring
    _ = w ^ (m + (m - 1)) - (ε : ℂ) * (starRingEnd ℂ w * w) ^ (m - 1) := by
          rw [← pow_add, ← mul_pow]
    _ = w ^ (2 * m - 1) - (ε : ℂ) * (w * starRingEnd ℂ w) ^ (m - 1) := by
          rw [hexp, mul_comm (starRingEnd ℂ w) w]

/-- Exact all-`k ≥ 5` Macaulay Sperner bound for `h_2 = 5`: for every `k ≥ 5` and `j ≤ k / 2`,
the Macaulay upper bound `(1, 3, 5, 7, ..., 2j+1)` never exceeds `k + 1`. -/
theorem macaulay_sperner_le_k_add_one (k j : ℕ) (hk : 5 ≤ k) (hj : j ≤ k / 2) :
    (if 2 ≤ j then 2 * j + 1 else if j = 1 then 3 else 1) ≤ k + 1 := by
  split_ifs <;> omega

/-! ## Section 7: Abstract Linear-Algebra Core of Way 2 (Condition (B) Failure) -/

/-- Abstract core of the Way 2 (`d ≥ 5, h_2 = 5`) contradiction:
if `p₁(e₁) : U → D₁` is surjective for all `e₁ ∈ Ω₁`, `p₂(e₂) : U → D₂` is surjective for all
`e₂ ∈ Ω₂`, and `p₁(e₁), p₂(e₂)` commute into a common target space `W`, then the subspace
`E := p₂(e₂) '' D₁ = p₁(e₁) '' D₂ ⊆ W` is completely independent of `(e₁, e₂) ∈ Ω₁ × Ω₂` and
contains `p₁(e₁)(p₂(e₂)(T))` for every `T ∈ U` and every `(e₁, e₂) ∈ Ω₁ × Ω₂`. -/
theorem way2_constant_space_commuting_surjection
    {K U D₁ D₂ W I₁ I₂ : Type*} [Field K]
    [AddCommGroup U] [Module K U]
    [AddCommGroup D₁] [Module K D₁]
    [AddCommGroup D₂] [Module K D₂]
    [AddCommGroup W] [Module K W]
    (p₁ : I₁ → U →ₗ[K] D₁) (p₂ : I₂ → U →ₗ[K] D₂)
    (q₂ : I₂ → D₁ →ₗ[K] W) (q₁ : I₁ → D₂ →ₗ[K] W)
    (hcomm : ∀ e₁ e₂ u, q₂ e₂ (p₁ e₁ u) = q₁ e₁ (p₂ e₂ u))
    (Ω₁ : Set I₁) (Ω₂ : Set I₂)
    (hsurj₁ : ∀ e₁ ∈ Ω₁, Function.Surjective (p₁ e₁))
    (hsurj₂ : ∀ e₂ ∈ Ω₂, Function.Surjective (p₂ e₂))
    (e₁₀ : I₁) (he₁₀ : e₁₀ ∈ Ω₁) (e₂₀ : I₂) (he₂₀ : e₂₀ ∈ Ω₂) :
    let E : Submodule K W := LinearMap.range (q₁ e₁₀)
    (∀ e₂ ∈ Ω₂, LinearMap.range (q₂ e₂) = E) ∧
    (∀ e₁ ∈ Ω₁, LinearMap.range (q₁ e₁) = E) ∧
    (∀ e₁ ∈ Ω₁, ∀ e₂ ∈ Ω₂, ∀ T : U, q₂ e₂ (p₁ e₁ T) ∈ E) := by
  intro E
  have hpair : ∀ e₁ ∈ Ω₁, ∀ e₂ ∈ Ω₂, LinearMap.range (q₂ e₂) = LinearMap.range (q₁ e₁) := by
    intro e₁ he₁ e₂ he₂
    ext w
    constructor
    · rintro ⟨d₁, rfl⟩
      rcases hsurj₁ e₁ he₁ d₁ with ⟨u, rfl⟩
      exact ⟨p₂ e₂ u, (hcomm e₁ e₂ u).symm⟩
    · rintro ⟨d₂, rfl⟩
      rcases hsurj₂ e₂ he₂ d₂ with ⟨u, rfl⟩
      exact ⟨p₁ e₁ u, hcomm e₁ e₂ u⟩
  have h2 : ∀ e₂ ∈ Ω₂, LinearMap.range (q₂ e₂) = E := fun e₂ he₂ ↦ hpair e₁₀ he₁₀ e₂ he₂
  have h1 : ∀ e₁ ∈ Ω₁, LinearMap.range (q₁ e₁) = E := fun e₁ he₁ ↦
    (hpair e₁ he₁ e₂₀ he₂₀).symm.trans (h2 e₂₀ he₂₀)
  refine ⟨h2, h1, fun e₁ he₁ e₂ he₂ T ↦ ?_⟩
  rw [← h2 e₂ he₂]
  exact ⟨p₁ e₁ T, rfl⟩

#print axioms weierstrass_four_cube_identity
#print axioms aronholdM8_skew
#print axioms koszulM9_rankOne_rank_le_two
#print axioms aronholdM8_rankOne_rank_le_two
#print axioms aronholdM8_det_eq_zero_of_rank_le_three
#print axioms not_borderRankLe3_of_aronhold_det_ne_zero
#print axioms aronhold_mul_adjII3b
#print axioms aronhold_mul_adjII2b
#print axioms aronhold_mul_adjII2a
#print axioms aronhold_mul_adjII3a
#print axioms aronhold_II3b_borderRank_gt_three
#print axioms aronhold_II2b_borderRank_gt_three
#print axioms aronhold_II2a_borderRank_gt_three
#print axioms aronhold_II3a_borderRank_gt_three
#print axioms sum_sq_not_real_product
#print axioms cubic_x_mul_sum_sq_not_real_split
#print axioms petersen_not_two_colorable
#print axioms two_slot_petersen_obstruction
#print axioms ii3b_brahmagupta_no_real_zero
#print axioms ii3b_scheme_elimination
#print axioms q3_regular_polygon_identity
#print axioms macaulay_sperner_le_k_add_one
#print axioms way2_constant_space_commuting_surjection

end RealBorderComonCore
