/-
Clean-room Lean 4 machine-checked proofs of the two infinite families resolving
Open Problem 3 of Parnas & Shraibman (Discrete Applied Mathematics 386, 2026):
  For every even n = 2k >= 8, the circulant matrix C_n is NOT the unique n x n
  {0,1} matrix with real rank 1 + n/2 and R_bin = R_bool = i = n.

Proved with ZERO sorries and standard axioms only (propext, Classical.choice, Quot.sound):
1. General pigeonhole lower bounds: for any {0,1} matrix A and isolation set S,
   |S| <= R_bool(A) <= R_bin(A) <= rows(A).
2. All-Tournament Theorem (for EVERY k >= 1 and EVERY tournament T on Fin k):
   M(T) = [[I_k + T, T^T], [T^T, I_k + T]] is a {0,1} matrix of size 2k x 2k with
   exact real rank k + 1 and an explicit 2k-element diagonal isolation set
   (hence R_bin = R_bool = i = 2k). Moreover, M(T_trans k) equals C_{2k}, and for
   EVERY k >= 4, M(T*_k) is NOT equivalent (under row/col perm & transpose) to C_{2k}.
3. All-Sparse-Bordering Theorem (for EVERY m >= 3, n = 2m + 2 >= 8):
   N_{2m+2} = [[C_{2m}, v, 0], [u^T, 0, 1], [0, 1, 1]] is a {0,1} matrix of size
   (2m+2) x (2m+2) with exact real rank m + 2 = 1 + n/2, an explicit (2m+2)-element
   isolation set (hence R_bin = R_bool = i = 2m+2), and a row of weight 2 != m + 1,
   so N_{2m+2} is NOT equivalent to M(T) for ANY tournament T on Fin (m + 1).
-/

import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic

open Matrix Finset BigOperators

namespace ParnasShraibman

/-! ## 1. Core Definitions & General Pigeonhole Lower Bounds -/

/-- A real matrix has entries strictly in `{0, 1}`. -/
def IsZeroOne {α β : Type*} (A : Matrix α β ℝ) : Prop :=
  ∀ i j, A i j = 0 ∨ A i j = 1

/-- Exact isolation-set definition from Parnas-Shraibman (2026):
a set of 1-entries with pairwise distinct rows, pairwise distinct columns,
and no two entries belonging to an all-one 2x2 submatrix. -/
def IsIsolationSet {α β : Type*} (A : Matrix α β ℝ) (S : Finset (α × β)) : Prop :=
  (∀ p ∈ S, A p.1 p.2 = 1) ∧
  (∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ ¬ (A p.1 q.2 = 1 ∧ A q.1 p.2 = 1))

/-- Boolean rank <= r: {0,1} factors U, V whose Boolean product equals A. -/
def HasBooleanRankAtMost {α β : Type*} (A : Matrix α β ℝ) (r : ℕ) : Prop :=
  ∃ (U : Matrix α (Fin r) ℝ) (V : Matrix (Fin r) β ℝ),
    IsZeroOne U ∧ IsZeroOne V ∧ ∀ i j, A i j = 1 ↔ ∃ t : Fin r, U i t = 1 ∧ V t j = 1

/-- Binary rank <= r: {0,1} factors U, V with exact real/integer matrix product U * V = A. -/
def HasBinaryRankAtMost {α β : Type*} (A : Matrix α β ℝ) (r : ℕ) : Prop :=
  ∃ (U : Matrix α (Fin r) ℝ) (V : Matrix (Fin r) β ℝ),
    IsZeroOne U ∧ IsZeroOne V ∧ U * V = A

/-- Equivalence of square matrices up to row/column permutations and optional transpose. -/
def MatrixEquiv {α β : Type*} (A : Matrix α α ℝ) (B : Matrix β β ℝ) : Prop :=
  ∃ (σ τ : β ≃ α),
    (∀ i j, A (σ i) (τ j) = B i j) ∨ (∀ i j, A (σ j) (τ i) = B i j)

theorem binary_implies_boolean {α β : Type*} {A : Matrix α β ℝ} {r : ℕ}
    (hA : IsZeroOne A) (hbin : HasBinaryRankAtMost A r) : HasBooleanRankAtMost A r := by
  rcases hbin with ⟨U, V, hU, hV, hUV⟩
  refine ⟨U, V, hU, hV, fun i j ↦ ?_⟩
  have hentry : (∑ t : Fin r, U i t * V t j) = A i j := by
    have := congr_fun (congr_fun hUV i) j
    simpa [Matrix.mul_apply] using this
  have hnonneg : ∀ t : Fin r, 0 ≤ U i t * V t j := fun t ↦ by
    rcases hU i t with h1 | h1 <;> rcases hV t j with h2 | h2 <;> simp [h1, h2]
  constructor
  · intro hA1
    by_contra hnone
    push Not at hnone
    have hzero : ∑ t : Fin r, U i t * V t j = 0 := by
      apply Finset.sum_eq_zero
      intro t _
      rcases hU i t with h1 | h1
      · simp [h1]
      · rcases hV t j with h2 | h2
        · simp [h2]
        · exact absurd h2 (hnone t h1)
    linarith
  · rintro ⟨t₀, ht1, ht2⟩
    have hge : 1 ≤ ∑ t : Fin r, U i t * V t j := by
      calc (1 : ℝ) = U i t₀ * V t₀ j := by simp [ht1, ht2]
        _ ≤ ∑ t : Fin r, U i t * V t j :=
          Finset.single_le_sum (fun t _ ↦ hnonneg t) (Finset.mem_univ t₀)
    rcases hA i j with h0 | h1
    · linarith
    · exact h1

theorem isolation_le_boolean_rank {α β : Type*} [DecidableEq α] [DecidableEq β]
    {A : Matrix α β ℝ} {S : Finset (α × β)} {r : ℕ}
    (hS : IsIsolationSet A S) (hbool : HasBooleanRankAtMost A r) : S.card ≤ r := by
  rcases hbool with ⟨U, V, _, _, hUV⟩
  have hex : ∀ p : S, ∃ t : Fin r, U p.1.1 t = 1 ∧ V t p.1.2 = 1 := fun p ↦
    (hUV p.1.1 p.1.2).mp (hS.1 p.1 p.2)
  choose f hfU hfV using hex
  have hinj : Function.Injective f := by
    intro p q hpq
    by_contra hne
    have hpne : p.1 ≠ q.1 := fun h ↦ hne (Subtype.ext h)
    have hno := (hS.2 p.1 p.2 q.1 q.2 hpne).2.2
    have h1 : A p.1.1 q.1.2 = 1 := (hUV p.1.1 q.1.2).mpr ⟨f p, hfU p, hpq ▸ hfV q⟩
    have h2 : A q.1.1 p.1.2 = 1 := (hUV q.1.1 p.1.2).mpr ⟨f p, hpq ▸ hfU q, hfV p⟩
    exact hno ⟨h1, h2⟩
  have hcard := Fintype.card_le_of_injective f hinj
  simpa using hcard

theorem isolation_le_binary_rank {α β : Type*} [DecidableEq α] [DecidableEq β]
    {A : Matrix α β ℝ} {S : Finset (α × β)} {r : ℕ}
    (hA : IsZeroOne A) (hS : IsIsolationSet A S) (hbin : HasBinaryRankAtMost A r) :
    S.card ≤ r :=
  isolation_le_boolean_rank hS (binary_implies_boolean hA hbin)

theorem row_binary_rank_le {α β : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α β ℝ} (hA : IsZeroOne A) : HasBinaryRankAtMost A (Fintype.card α) := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let U : Matrix α (Fin (Fintype.card α)) ℝ := Matrix.of fun i t ↦ if e i = t then 1 else 0
  let V : Matrix (Fin (Fintype.card α)) β ℝ := Matrix.of fun t j ↦ A (e.symm t) j
  refine ⟨U, V, ?_, ?_, ?_⟩
  · intro i t; simp only [U, Matrix.of_apply]; split_ifs <;> simp
  · intro t j; exact hA (e.symm t) j
  · ext i j
    simp [U, V, Matrix.mul_apply]

/-! ## 2. Block-Diagonal Rank & Algebraic Helpers -/

lemma rank_mul_eq_left_of_isUnit {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) {U : Matrix n n ℝ} (hU : IsUnit U) : (A * U).rank = A.rank :=
  Matrix.rank_mul_eq_left_of_isUnit_det U A ((Matrix.isUnit_iff_isUnit_det U).mp hU)

lemma rank_mul_eq_right_of_isUnit {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    {U : Matrix m m ℝ} (hU : IsUnit U) (A : Matrix m n ℝ) : (U * A).rank = A.rank :=
  Matrix.rank_mul_eq_right_of_isUnit_det U A ((Matrix.isUnit_iff_isUnit_det U).mp hU)

lemma finrank_submodule_prod {M N : Type*} [AddCommGroup M] [Module ℝ M] [Module.Finite ℝ M]
    [AddCommGroup N] [Module ℝ N] [Module.Finite ℝ N]
    (S : Submodule ℝ M) (T : Submodule ℝ N) :
    Module.finrank ℝ (S.prod T) = Module.finrank ℝ S + Module.finrank ℝ T := by
  let e : (S.prod T) ≃ₗ[ℝ] S × T :=
    { toFun := fun x ↦ (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun y ↦ ⟨(y.1.1, y.2.1), ⟨y.1.2, y.2.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [LinearEquiv.finrank_eq e, Module.finrank_prod]

lemma rank_fromBlocks_zero {m n o p : Type*} [Fintype m] [Fintype n] [Fintype o] [Fintype p]
    [DecidableEq m] [DecidableEq n] [DecidableEq o] [DecidableEq p]
    (A : Matrix m n ℝ) (D : Matrix o p ℝ) :
    (Matrix.fromBlocks A (0 : Matrix m p ℝ) (0 : Matrix o n ℝ) D).rank = A.rank + D.rank := by
  let eOut : (m ⊕ o → ℝ) ≃ₗ[ℝ] (m → ℝ) × (o → ℝ) :=
    LinearEquiv.sumArrowLequivProdArrow m o ℝ ℝ
  let eIn : (n ⊕ p → ℝ) ≃ₗ[ℝ] (n → ℝ) × (p → ℝ) :=
    LinearEquiv.sumArrowLequivProdArrow n p ℝ ℝ
  have hcomm :
      eOut.toLinearMap.comp ((Matrix.fromBlocks A 0 0 D).mulVecLin.comp eIn.symm.toLinearMap) =
      LinearMap.prodMap A.mulVecLin D.mulVecLin := by
    apply LinearMap.ext
    intro v
    apply Prod.ext
    · funext i
      simp [eOut, eIn, Matrix.mulVec, dotProduct, LinearEquiv.sumArrowLequivProdArrow,
        Equiv.sumArrowEquivProdArrow]
    · funext i
      simp [eOut, eIn, Matrix.mulVec, dotProduct, LinearEquiv.sumArrowLequivProdArrow,
        Equiv.sumArrowEquivProdArrow]
  have hrange :
      LinearMap.range (eOut.toLinearMap.comp
        ((Matrix.fromBlocks A 0 0 D).mulVecLin.comp eIn.symm.toLinearMap)) =
      (LinearMap.range A.mulVecLin).prod (LinearMap.range D.mulVecLin) := by
    rw [hcomm, LinearMap.range_prodMap]
  have h1 :
      Module.finrank ℝ (LinearMap.range (Matrix.fromBlocks A 0 0 D).mulVecLin) =
      Module.finrank ℝ (LinearMap.range (eOut.toLinearMap.comp
        ((Matrix.fromBlocks A 0 0 D).mulVecLin.comp eIn.symm.toLinearMap))) := by
    rw [LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
    exact (LinearEquiv.finrank_map_eq eOut _).symm
  rw [Matrix.rank, Matrix.rank, Matrix.rank, h1, hrange, finrank_submodule_prod]

lemma rank_allOnes {k : ℕ} (hk : 1 ≤ k) :
    (Matrix.of (fun (_ _ : Fin k) ↦ (1 : ℝ))).rank = 1 := by
  let J : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  have hle : J.rank ≤ 1 := by
    have hJ : J = Matrix.vecMulVec (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) := by
      ext i j; simp [J, Matrix.vecMulVec_apply]
    rw [hJ]
    exact Matrix.rank_vecMulVec_le _ _
  have hpos : 0 < J.rank := by
    by_contra h0
    have hrz : J.rank = 0 := Nat.eq_zero_of_not_pos h0
    have hbot : LinearMap.range J.mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp hrz
    let e0 : Fin k → ℝ := fun j ↦ if j = ⟨0, hk⟩ then 1 else 0
    have hmem : J.mulVecLin e0 ∈ LinearMap.range J.mulVecLin := ⟨e0, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    have hval := congr_fun hmem ⟨0, hk⟩
    simp [J, e0, Matrix.mulVec, dotProduct] at hval
  change J.rank = 1
  omega

lemma rank_one_add_skew {k : ℕ} (S : Matrix (Fin k) (Fin k) ℝ) (hS : Sᵀ = -S) :
    (1 + S).rank = k := by
  have hker : LinearMap.ker (1 + S).mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
    have hdot0 : dotProduct x ((1 + S) *ᵥ x) = 0 := by rw [hx, dotProduct_zero]
    have hskew : dotProduct x (S *ᵥ x) = 0 := by
      have h1 : dotProduct x (S *ᵥ x) = dotProduct (Sᵀ *ᵥ x) x := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      rw [hS, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm (S *ᵥ x) x] at h1
      linarith
    have hxx : dotProduct x x = 0 := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, hskew, add_zero] at hdot0
      exact hdot0
    ext i
    have hsum : ∑ j : Fin k, x j * x j = 0 := hxx
    have hterm : x i * x i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (x j)).mp hsum i
        (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hterm
  have hrn := LinearMap.finrank_range_add_finrank_ker (1 + S).mulVecLin
  rw [hker, finrank_bot, add_zero, Module.finrank_fin_fun] at hrn
  exact hrn

/-! ## 3. Part A — The All-Tournament Theorem (M(T) for ALL k >= 1 and ALL T) -/

/-- A tournament adjacency matrix on `Fin k`: {0,1}-valued, zero diagonal, T + T^T = J - I. -/
def IsTournament {k : ℕ} (T : Matrix (Fin k) (Fin k) ℝ) : Prop :=
  IsZeroOne T ∧ (∀ i, T i i = 0) ∧ (∀ i j, i ≠ j → T i j + T j i = 1)

/-- The 2k x 2k tournament block matrix M(T) = [[I_k + T, T^T], [T^T, I_k + T]]. -/
def tournamentMatrix {k : ℕ} (T : Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ :=
  Matrix.fromBlocks (1 + T) Tᵀ Tᵀ (1 + T)

theorem tournamentMatrix_zero_one {k : ℕ} {T : Matrix (Fin k) (Fin k) ℝ} (hT : IsTournament T) :
    IsZeroOne (tournamentMatrix T) := by
  intro x y
  cases x with
  | inl i =>
    cases y with
    | inl j =>
      simp only [tournamentMatrix, Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; right; simp [hT.2.1 i]
      · simp only [hij, ↓reduceIte, zero_add]; exact hT.1 i j
    | inr j =>
      simpa [tournamentMatrix] using hT.1 j i
  | inr i =>
    cases y with
    | inl j =>
      simpa [tournamentMatrix] using hT.1 j i
    | inr j =>
      simp only [tournamentMatrix, Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; right; simp [hT.2.1 i]
      · simp only [hij, ↓reduceIte, zero_add]; exact hT.1 i j

/-- Explicit diagonal isolation set of size 2k in M(T). -/
def diagSet (α : Type*) [Fintype α] [DecidableEq α] : Finset (α × α) :=
  Finset.univ.image fun x ↦ (x, x)

lemma card_diagSet (α : Type*) [Fintype α] [DecidableEq α] :
    (diagSet α).card = Fintype.card α := by
  rw [diagSet, Finset.card_image_of_injective _ (fun a b h ↦ (Prod.mk.inj h).1), Finset.card_univ]

theorem tournamentMatrix_diag_isolation {k : ℕ} {T : Matrix (Fin k) (Fin k) ℝ}
    (hT : IsTournament T) :
    IsIsolationSet (tournamentMatrix T) (diagSet (Fin k ⊕ Fin k)) := by
  constructor
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩
    cases x with
    | inl i => simp [tournamentMatrix, hT.2.1 i]
    | inr i => simp [tournamentMatrix, hT.2.1 i]
  · intro p hp q hq hpq
    rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hq with ⟨y, _, rfl⟩
    have hxy : x ≠ y := fun h ↦ hpq (by rw [h])
    refine ⟨hxy, hxy, ?_⟩
    rintro ⟨h1, h2⟩
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        have hij : i ≠ j := fun h ↦ hxy (by rw [h])
        simp [tournamentMatrix, hij, hij.symm] at h1 h2
        linarith [hT.2.2 i j hij]
      | inr j =>
        by_cases hij : i = j
        · subst hij; simp [tournamentMatrix, hT.2.1 i] at h1
        · simp [tournamentMatrix] at h1 h2
          linarith [hT.2.2 i j hij]
    | inr i =>
      cases y with
      | inl j =>
        by_cases hij : i = j
        · subst hij; simp [tournamentMatrix, hT.2.1 i] at h1
        · simp [tournamentMatrix] at h1 h2
          linarith [hT.2.2 i j hij]
      | inr j =>
        have hij : i ≠ j := fun h ↦ hxy (by rw [h])
        simp [tournamentMatrix, hij, hij.symm] at h1 h2
        linarith [hT.2.2 i j hij]

/-- For EVERY tournament T on Fin k (k >= 1), M(T) has exact real rank k + 1. -/
theorem tournamentMatrix_rank {k : ℕ} (hk : 1 ≤ k) {T : Matrix (Fin k) (Fin k) ℝ}
    (hT : IsTournament T) : (tournamentMatrix T).rank = k + 1 := by
  let P : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ :=
    Matrix.fromBlocks 1 1 1 (-1)
  have hP2 : P * P = (2 : ℝ) • (1 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ) := by
    simp only [P, Matrix.fromBlocks_multiply, mul_one, one_mul, mul_neg, neg_mul, neg_neg,
      add_neg_cancel, neg_add_cancel]
    ext x y
    cases x <;> cases y <;> simp [Matrix.one_apply] <;> split_ifs <;> norm_num
  have hP_unit : IsUnit P := by
    refine ⟨⟨P, (1 / 2 : ℝ) • P, ?_, ?_⟩, rfl⟩
    · rw [Matrix.mul_smul, hP2, smul_smul]; norm_num
    · rw [Matrix.smul_mul, hP2, smul_smul]; norm_num
  have hsum : (1 : Matrix (Fin k) (Fin k) ℝ) + T + Tᵀ = Matrix.of fun _ _ ↦ (1 : ℝ) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.transpose_apply, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; simp [hT.2.1 i]
    · simp only [hij, ↓reduceIte, zero_add]; exact hT.2.2 i j hij
  let J : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  let S : Matrix (Fin k) (Fin k) ℝ := T - Tᵀ
  have hS_skew : Sᵀ = -S := by simp [S]
  have hconj :
      P * tournamentMatrix T * P =
      Matrix.fromBlocks ((2 : ℝ) • J) 0 0 ((2 : ℝ) • (1 + S)) := by
    simp only [P, tournamentMatrix, Matrix.fromBlocks_multiply, one_mul, mul_one, neg_mul,
      mul_neg, neg_neg]
    congr 1
    · ext i j
      have h1 := congr_fun (congr_fun hsum i) j
      simp only [J, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h1 ⊢
      linarith
    · ext i j; simp; ring
    · ext i j; simp
    · ext i j
      simp only [S, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
        smul_eq_mul]
      ring
  have hrk : (tournamentMatrix T).rank =
      (Matrix.fromBlocks ((2 : ℝ) • J) 0 0 ((2 : ℝ) • (1 + S))).rank := by
    rw [← hconj, rank_mul_eq_left_of_isUnit _ hP_unit, rank_mul_eq_right_of_isUnit hP_unit]
  rw [hrk, rank_fromBlocks_zero]
  have h2nz : (2 : ℝ) ∈ nonZeroDivisors ℝ := by
    rw [mem_nonZeroDivisors_iff_ne_zero]; norm_num
  rw [Matrix.rank_smul_of_mem_nonZeroDivisors J h2nz,
      Matrix.rank_smul_of_mem_nonZeroDivisors (1 + S) h2nz,
      rank_allOnes hk, rank_one_add_skew S hS_skew]
  omega

/-- Every row and every column of M(T) has exact weight k. -/
lemma tournamentMatrix_row_sum {k : ℕ} {T : Matrix (Fin k) (Fin k) ℝ} (hT : IsTournament T)
    (x : Fin k ⊕ Fin k) : ∑ y : Fin k ⊕ Fin k, tournamentMatrix T x y = (k : ℝ) := by
  have hrow_pair : ∀ i : Fin k, ∑ j : Fin k, ((1 + T) i j + Tᵀ i j) = (k : ℝ) := fun i ↦ by
    have h1 : ∀ j : Fin k, (1 + T) i j + Tᵀ i j = 1 := fun j ↦ by
      simp only [Matrix.add_apply, Matrix.one_apply, Matrix.transpose_apply]
      by_cases hij : i = j
      · subst hij; simp [hT.2.1 i]
      · simp only [hij, ↓reduceIte, zero_add]; exact hT.2.2 i j hij
    rw [Finset.sum_congr rfl fun j _ ↦ h1 j]
    simp
  cases x with
  | inl i =>
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    exact hrow_pair i
  | inr i =>
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    simpa [tournamentMatrix, add_comm] using hrow_pair i

lemma tournamentMatrix_col_sum {k : ℕ} {T : Matrix (Fin k) (Fin k) ℝ} (hT : IsTournament T)
    (y : Fin k ⊕ Fin k) : ∑ x : Fin k ⊕ Fin k, tournamentMatrix T x y = (k : ℝ) := by
  have hTT : IsTournament Tᵀ := by
    refine ⟨fun i j ↦ hT.1 j i, fun i ↦ hT.2.1 i, fun i j hij ↦ ?_⟩
    simpa [add_comm] using hT.2.2 j i hij.symm
  have htr : ∀ x, tournamentMatrix T x y = tournamentMatrix Tᵀ y x := fun x ↦ by
    cases x <;> cases y <;> simp [tournamentMatrix, Matrix.one_apply, eq_comm]
  simp_rw [htr]
  exact tournamentMatrix_row_sum hTT y

/-! ## 4. Non-Isomorphism of M(T*_k) and C_{2k} for EVERY k >= 4 -/

/-- Transitive tournament on `Fin k`: arc i -> j iff i < j. -/
def transTournament (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦ if i.val < j.val then 1 else 0

lemma isTournament_trans (k : ℕ) : IsTournament (transTournament k) := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · simp only [transTournament, Matrix.of_apply]; split_ifs <;> simp
  · simp [transTournament]
  · simp only [transTournament, Matrix.of_apply]
    have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    split_ifs <;> norm_num <;> omega

/-- Circulant matrix C_{2k} from Parnas-Shraibman: entry (i, j) = 1 iff (j - i) mod 2k < k. -/
def circulantC2k (k : ℕ) : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ :=
  Matrix.of fun i j ↦ if (j.val + 2 * k - i.val) % (2 * k) < k then 1 else 0

/-- Canonical bijection Fin k ⊕ Fin k ≃ Fin (2 * k). -/
def sumEquivFin2k (k : ℕ) : Fin k ⊕ Fin k ≃ Fin (2 * k) where
  toFun
    | Sum.inl i => ⟨i.val, by omega⟩
    | Sum.inr i => ⟨k + i.val, by omega⟩
  invFun x :=
    if h : x.val < k then Sum.inl ⟨x.val, h⟩
    else Sum.inr ⟨x.val - k, by omega⟩
  left_inv x := by
    cases x with
    | inl i => simp [i.isLt]
    | inr i =>
      have h : ¬ (k + i.val < k) := by omega
      simp [h]
  right_inv x := by
    by_cases h : x.val < k
    · simp [h]
    · simp only [h, ↓reduceDIte]
      ext
      dsimp
      omega

/-- M(T_trans k) is literally equal to C_{2k} under the canonical bijection `sumEquivFin2k`. -/
theorem tournamentMatrix_trans_eq_C2k (k : ℕ) (x y : Fin k ⊕ Fin k) :
    tournamentMatrix (transTournament k) x y =
    circulantC2k k (sumEquivFin2k k x) (sumEquivFin2k k y) := by
  cases x with
  | inl i =>
    cases y with
    | inl j =>
      simp only [tournamentMatrix, transTournament, circulantC2k, sumEquivFin2k,
        Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.one_apply,
        Matrix.of_apply]
      have hi := i.isLt; have hj := j.isLt
      have hk0 : k ≠ 0 := by omega
      by_cases hle : i.val ≤ j.val
      · have hmod : (j.val + 2 * k - i.val) % (2 * k) = j.val - i.val := by
          have : j.val + 2 * k - i.val = (j.val - i.val) + 2 * k := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        have hlt : j.val - i.val < k := by omega
        by_cases heq : i = j
        · subst heq; simp [hk0]
        · have : i.val < j.val := by omega
          simp [heq, this, hlt]
      · have hmod : (j.val + 2 * k - i.val) % (2 * k) = j.val + 2 * k - i.val :=
          Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        have hne : i ≠ j := fun h ↦ by omega
        have hnlt : ¬ (i.val < j.val) := by omega
        have hge : ¬ (j.val + 2 * k - i.val < k) := by omega
        simp [hne, hnlt, hge]
    | inr j =>
      simp only [tournamentMatrix, transTournament, circulantC2k, sumEquivFin2k,
        Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₂, Matrix.transpose_apply, Matrix.of_apply]
      have hi := i.isLt; have hj := j.isLt
      have hmod : (k + j.val + 2 * k - i.val) % (2 * k) = k + j.val - i.val := by
        have : k + j.val + 2 * k - i.val = (k + j.val - i.val) + 2 * k := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      by_cases hlt : j.val < i.val
      · have h1 : k + j.val - i.val < k := by omega
        simp [hlt, h1]
      · have h1 : ¬ (k + j.val - i.val < k) := by omega
        simp [hlt, h1]
  | inr i =>
    cases y with
    | inl j =>
      simp only [tournamentMatrix, transTournament, circulantC2k, sumEquivFin2k,
        Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply, Matrix.of_apply]
      have hi := i.isLt; have hj := j.isLt
      have hmod : (j.val + 2 * k - (k + i.val)) % (2 * k) = j.val + k - i.val := by
        have : j.val + 2 * k - (k + i.val) = j.val + k - i.val := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      by_cases hlt : j.val < i.val
      · have h1 : j.val + k - i.val < k := by omega
        simp [hlt, h1]
      · have h1 : ¬ (j.val + k - i.val < k) := by omega
        simp [hlt, h1]
    | inr j =>
      simp only [tournamentMatrix, transTournament, circulantC2k, sumEquivFin2k,
        Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.one_apply,
        Matrix.of_apply]
      have hi := i.isLt; have hj := j.isLt
      have hk0 : k ≠ 0 := by omega
      by_cases hle : i.val ≤ j.val
      · have hmod : (k + j.val + 2 * k - (k + i.val)) % (2 * k) = j.val - i.val := by
          have : k + j.val + 2 * k - (k + i.val) = (j.val - i.val) + 2 * k := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        have hlt : j.val - i.val < k := by omega
        by_cases heq : i = j
        · subst heq; simp [hk0]
        · have : i.val < j.val := by omega
          simp [heq, this, hlt]
      · have hmod : (k + j.val + 2 * k - (k + i.val)) % (2 * k) = j.val + 2 * k - i.val := by
          have : k + j.val + 2 * k - (k + i.val) = j.val + 2 * k - i.val := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        have hne : i ≠ j := fun h ↦ by omega
        have hnlt : ¬ (i.val < j.val) := by omega
        have hge : ¬ (j.val + 2 * k - i.val < k) := by omega
        simp [hne, hnlt, hge]

/-- Flipped tournament T*_k (for k >= 4): transitive tournament with arc (1, 3) reversed. -/
def starTournament (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦
    if i.val = 1 ∧ j.val = 3 then 0
    else if i.val = 3 ∧ j.val = 1 then 1
    else if i.val < j.val then 1 else 0

lemma isTournament_star (k : ℕ) : IsTournament (starTournament k) := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · simp only [starTournament, Matrix.of_apply]; split_ifs <;> simp
  · simp only [starTournament, Matrix.of_apply]; split_ifs <;> norm_num <;> omega
  · simp only [starTournament, Matrix.of_apply]
    have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    split_ifs <;> norm_num <;> omega

/-- Number of ordered distinct row pairs with inner product equal to `target`. -/
noncomputable def rowIPCount {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℝ) (target : ℝ) : ℕ :=
  letI := Classical.decPred fun p : α × α ↦ (∑ c : α, A p.1 c * A p.2 c) = target
  (Finset.univ.offDiag.filter fun p ↦ (∑ c : α, A p.1 c * A p.2 c) = target).card

/-- Symmetric inner-product count (rows + cols): invariant under row perm, col perm, AND transpose! -/
noncomputable def symIPCount {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℝ) (target : ℝ) : ℕ :=
  rowIPCount A target + rowIPCount Aᵀ target

lemma rowIPCount_perm {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {A : Matrix α α ℝ} {B : Matrix β β ℝ} (σ τ : β ≃ α)
    (h : ∀ i j, A (σ i) (τ j) = B i j) (target : ℝ) :
    rowIPCount A target = rowIPCount B target := by
  classical
  unfold rowIPCount
  symm
  refine Finset.card_bij (fun p _ ↦ (σ p.1, σ p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and] at hp ⊢
    refine ⟨fun hEq ↦ hp.1 (σ.injective hEq), ?_⟩
    rw [← hp.2]
    exact (Fintype.sum_equiv τ (fun c ↦ B p.1 c * B p.2 c)
      (fun c ↦ A (σ p.1) c * A (σ p.2) c) (fun c ↦ by rw [h, h])).symm
  · intro p _ q _ hpq
    exact Prod.ext (σ.injective (Prod.mk.inj hpq).1) (σ.injective (Prod.mk.inj hpq).2)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and] at hp
    refine ⟨(σ.symm p.1, σ.symm p.2), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and]
    refine ⟨fun hEq ↦ hp.1 (σ.symm.injective hEq), ?_⟩
    rw [← hp.2]
    exact Fintype.sum_equiv τ (fun c ↦ B (σ.symm p.1) c * B (σ.symm p.2) c)
      (fun c ↦ A p.1 c * A p.2 c)
      (fun c ↦ by rw [← h, ← h, σ.apply_symm_apply, σ.apply_symm_apply])

lemma symIPCount_invariant {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {A : Matrix α α ℝ} {B : Matrix β β ℝ} (h : MatrixEquiv A B) (target : ℝ) :
    symIPCount A target = symIPCount B target := by
  rcases h with ⟨σ, τ, hdir | htr⟩
  · unfold symIPCount
    have h1 := rowIPCount_perm σ τ hdir target
    have h2 : rowIPCount Aᵀ target = rowIPCount Bᵀ target :=
      rowIPCount_perm τ σ (fun i j ↦ hdir j i) target
    omega
  · unfold symIPCount
    have h1 : rowIPCount A target = rowIPCount Bᵀ target :=
      rowIPCount_perm σ τ (fun i j ↦ htr j i) target
    have h2 : rowIPCount Aᵀ target = rowIPCount B target :=
      rowIPCount_perm τ σ (fun i j ↦ htr i j) target
    omega

/-- Exact inner product of rows `inl i` and `inl j` (i != j) of M(T):
r_i · r_j = 1 + #{m != i, j : T i m = T j m}. -/
lemma tournamentMatrix_inl_dot {k : ℕ} {T : Matrix (Fin k) (Fin k) ℝ} (hT : IsTournament T)
    {i j : Fin k} (hij : i ≠ j) :
    (∑ c : Fin k ⊕ Fin k, tournamentMatrix T (Sum.inl i) c * tournamentMatrix T (Sum.inl j) c) =
    1 + ((Finset.univ.filter fun m : Fin k ↦ m ≠ i ∧ m ≠ j ∧ T i m = T j m).card : ℝ) := by
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  have hterm : ∀ m : Fin k,
      tournamentMatrix T (Sum.inl i) (Sum.inl m) * tournamentMatrix T (Sum.inl j) (Sum.inl m) +
      tournamentMatrix T (Sum.inl i) (Sum.inr m) * tournamentMatrix T (Sum.inl j) (Sum.inr m) =
      if m = i then T j i
      else if m = j then T i j
      else if T i m = T j m then 1 else 0 := fun m ↦ by
    simp only [tournamentMatrix, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.add_apply, Matrix.one_apply, Matrix.transpose_apply]
    by_cases hmi : m = i
    · subst hmi
      simp [hij.symm, hT.2.1 m]
    · by_cases hmj : m = j
      · subst hmj
        simp [hmi, hij, hT.2.1 m]
      · simp only [hmi, hmj, Ne.symm hmi, Ne.symm hmj, ↓reduceIte, zero_add]
        have hmi_or := hT.2.2 i m (Ne.symm hmi)
        have hmj_or := hT.2.2 j m (Ne.symm hmj)
        rcases hT.1 i m with h1 | h1 <;> rcases hT.1 j m with h2 | h2 <;>
          simp only [h1, h2] <;> split_ifs <;> nlinarith
  simp_rw [hterm]
  have hsplit :
      ∑ m : Fin k, (if m = i then T j i else if m = j then T i j else if T i m = T j m then 1 else 0) =
      T j i + T i j +
        ∑ m ∈ (Finset.univ.erase i).erase j, (if T i m = T j m then (1 : ℝ) else 0) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase _ _ hj_mem]
    simp only [hij.symm, ↓reduceIte]
    rw [add_assoc]
    congr 1
    congr 1
    apply Finset.sum_congr rfl
    intro m hm
    have hmj : m ≠ j := (Finset.mem_erase.mp hm).1
    have hmi : m ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
    simp [hmi, hmj]
  rw [hsplit, add_comm (T j i) (T i j), hT.2.2 i j hij]
  congr 1
  rw [Finset.sum_boole]
  congr 2
  apply Finset.ext
  intro m
  simp [and_left_comm, and_comm]

/-- Complement row relations for inner products in M(T). -/
lemma tournamentMatrix_row_comp {k : ℕ} {T : Matrix (Fin k) (Fin k) ℝ} (hT : IsTournament T)
    (i : Fin k) (c : Fin k ⊕ Fin k) :
    tournamentMatrix T (Sum.inr i) c = 1 - tournamentMatrix T (Sum.inl i) c := by
  cases c with
  | inl j =>
    simp only [tournamentMatrix, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₁₁,
      Matrix.add_apply, Matrix.one_apply, Matrix.transpose_apply]
    by_cases hij : i = j
    · subst hij; simp [hT.2.1 i]
    · simp only [hij, ↓reduceIte, zero_add]; linarith [hT.2.2 i j hij]
  | inr j =>
    simp only [tournamentMatrix, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₂,
      Matrix.add_apply, Matrix.one_apply, Matrix.transpose_apply]
    by_cases hij : i = j
    · subst hij; simp [hT.2.1 i]
    · simp only [hij, ↓reduceIte, zero_add]; linarith [hT.2.2 i j hij]

lemma tournamentMatrix_dot_relations {k : ℕ} {T : Matrix (Fin k) (Fin k) ℝ} (hT : IsTournament T)
    (i j : Fin k) :
    (∑ c, tournamentMatrix T (Sum.inr i) c * tournamentMatrix T (Sum.inr j) c) =
      (∑ c, tournamentMatrix T (Sum.inl i) c * tournamentMatrix T (Sum.inl j) c) ∧
    (∑ c, tournamentMatrix T (Sum.inl i) c * tournamentMatrix T (Sum.inr j) c) =
      (k : ℝ) - (∑ c, tournamentMatrix T (Sum.inl i) c * tournamentMatrix T (Sum.inl j) c) ∧
    (∑ c, tournamentMatrix T (Sum.inr i) c * tournamentMatrix T (Sum.inl j) c) =
      (k : ℝ) - (∑ c, tournamentMatrix T (Sum.inl i) c * tournamentMatrix T (Sum.inl j) c) := by
  have hri := tournamentMatrix_row_sum hT (Sum.inl i)
  have hrj := tournamentMatrix_row_sum hT (Sum.inl j)
  have hcard : ∑ _c : Fin k ⊕ Fin k, (1 : ℝ) = 2 * (k : ℝ) := by
    simp [two_mul]
  have h1 : ∑ c, tournamentMatrix T (Sum.inl i) c * tournamentMatrix T (Sum.inr j) c =
      (k : ℝ) - ∑ c, tournamentMatrix T (Sum.inl i) c * tournamentMatrix T (Sum.inl j) c := by
    simp_rw [tournamentMatrix_row_comp hT j, mul_sub, mul_one, Finset.sum_sub_distrib, hri]
  have h2 : ∑ c, tournamentMatrix T (Sum.inr i) c * tournamentMatrix T (Sum.inl j) c =
      (k : ℝ) - ∑ c, tournamentMatrix T (Sum.inl i) c * tournamentMatrix T (Sum.inl j) c := by
    simp_rw [tournamentMatrix_row_comp hT i, sub_mul, one_mul, Finset.sum_sub_distrib, hrj]
  have h3 : ∑ c, tournamentMatrix T (Sum.inr i) c * tournamentMatrix T (Sum.inr j) c =
      ∑ c, tournamentMatrix T (Sum.inl i) c * tournamentMatrix T (Sum.inl j) c := by
    simp_rw [tournamentMatrix_row_comp hT i, tournamentMatrix_row_comp hT j]
    have : ∀ c : Fin k ⊕ Fin k,
        (1 - tournamentMatrix T (Sum.inl i) c) * (1 - tournamentMatrix T (Sum.inl j) c) =
        1 - tournamentMatrix T (Sum.inl i) c - tournamentMatrix T (Sum.inl j) c +
        tournamentMatrix T (Sum.inl i) c * tournamentMatrix T (Sum.inl j) c := fun c ↦ by ring
    simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, hcard, hri, hrj]
    ring
  exact ⟨h3, h1, h2⟩

/-- Lower bound: for k >= 4, rowIPCount (M(T_trans k)) (k - 1) >= 4 * k. -/
lemma trans_rowIPCount_ge {k : ℕ} (hk : 4 ≤ k) :
    4 * k ≤ rowIPCount (tournamentMatrix (transTournament k)) ((k : ℝ) - 1) := by
  classical
  let M := tournamentMatrix (transTournament k)
  let hT := isTournament_trans k
  let nextF : Fin k → Fin k := fun a ↦ ⟨(a.val + 1) % k, Nat.mod_lt _ (by omega)⟩
  have hnext_val_lt : ∀ a : Fin k, a.val + 1 < k → (nextF a).val = a.val + 1 := fun a h ↦ by
    simp only [nextF]; exact Nat.mod_eq_of_lt h
  have hnext_val_last : ∀ a : Fin k, ¬ (a.val + 1 < k) → (nextF a).val = 0 := fun a h ↦ by
    have ha := a.isLt
    simp only [nextF]
    rw [show a.val + 1 = k by omega, Nat.mod_self]
  have hnext_ne : ∀ a : Fin k, a ≠ nextF a := fun a h ↦ by
    have hv := congr_arg Fin.val h
    have ha := a.isLt
    by_cases h1 : a.val + 1 < k
    · rw [hnext_val_lt a h1] at hv; omega
    · rw [hnext_val_last a h1] at hv; omega
  have hnext_inj : Function.Injective nextF := fun a b h ↦ by
    have hv := congr_arg Fin.val h
    have ha := a.isLt; have hb := b.isLt
    ext
    by_cases h1 : a.val + 1 < k <;> by_cases h2 : b.val + 1 < k
    · rw [hnext_val_lt a h1, hnext_val_lt b h2] at hv; omega
    · rw [hnext_val_lt a h1, hnext_val_last b h2] at hv; omega
    · rw [hnext_val_last a h1, hnext_val_lt b h2] at hv; omega
    · omega
  let pairOf : Fin k × Fin 4 → (Fin k ⊕ Fin k) × (Fin k ⊕ Fin k) := fun ⟨a, t⟩ ↦
    if a.val + 1 < k then
      match t.val with
      | 0 => (Sum.inl a, Sum.inl (nextF a))
      | 1 => (Sum.inl (nextF a), Sum.inl a)
      | 2 => (Sum.inr a, Sum.inr (nextF a))
      | _ => (Sum.inr (nextF a), Sum.inr a)
    else
      match t.val with
      | 0 => (Sum.inl a, Sum.inr (nextF a))
      | 1 => (Sum.inr (nextF a), Sum.inl a)
      | 2 => (Sum.inr a, Sum.inl (nextF a))
      | _ => (Sum.inl (nextF a), Sum.inr a)
  have hmem : ∀ z : Fin k × Fin 4,
      pairOf z ∈ Finset.univ.offDiag.filter (fun p ↦ (∑ c, M p.1 c * M p.2 c) = (k : ℝ) - 1) := by
    rintro ⟨a, t⟩
    simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and]
    have ha := a.isLt
    by_cases hlt : a.val + 1 < k
    · have hnv := hnext_val_lt a hlt
      have hdot : ∑ c, M (Sum.inl a) c * M (Sum.inl (nextF a)) c = (k : ℝ) - 1 := by
        rw [tournamentMatrix_inl_dot hT (hnext_ne a)]
        have hflt : (Finset.univ.filter fun m : Fin k ↦
            m ≠ a ∧ m ≠ nextF a ∧ transTournament k a m = transTournament k (nextF a) m) =
            (Finset.univ.erase a).erase (nextF a) := by
          apply Finset.ext
          intro m
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
          simp only [transTournament, Matrix.of_apply]
          constructor
          · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
          · rintro ⟨h2, h1⟩
            refine ⟨h1, h2, ?_⟩
            have h1v : m.val ≠ a.val := fun e ↦ h1 (Fin.ext e)
            have h2v : m.val ≠ a.val + 1 := fun e ↦ h2 (Fin.ext (by omega))
            rw [hnv]
            split_ifs <;> norm_num <;> omega
        rw [hflt, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨(hnext_ne a).symm, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        have : ((k - 1 - 1 : ℕ) : ℝ) = (k : ℝ) - 2 := by
          rw [show k - 1 - 1 = k - 2 by omega, Nat.cast_sub (by omega : 2 ≤ k)]; norm_num
        linarith
      have hdot_sym : ∑ c, M (Sum.inl (nextF a)) c * M (Sum.inl a) c = (k : ℝ) - 1 := by
        simpa [mul_comm] using hdot
      have hrel := tournamentMatrix_dot_relations hT a (nextF a)
      have hrel2 := tournamentMatrix_dot_relations hT (nextF a) a
      fin_cases t <;> simp only [pairOf, hlt, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two]
      · exact ⟨fun h ↦ hnext_ne a (Sum.inl.inj h), hdot⟩
      · exact ⟨fun h ↦ (hnext_ne a).symm (Sum.inl.inj h), hdot_sym⟩
      · exact ⟨fun h ↦ hnext_ne a (Sum.inr.inj h), by rw [hrel.1, hdot]⟩
      · exact ⟨fun h ↦ (hnext_ne a).symm (Sum.inr.inj h), by rw [hrel2.1, hdot_sym]⟩
    · have ha_eq : a.val = k - 1 := by omega
      have hnext0 := hnext_val_last a hlt
      have hdot : ∑ c, M (Sum.inl a) c * M (Sum.inl (nextF a)) c = 1 := by
        rw [tournamentMatrix_inl_dot hT (hnext_ne a)]
        have hflt : (Finset.univ.filter fun m : Fin k ↦
            m ≠ a ∧ m ≠ nextF a ∧ transTournament k a m = transTournament k (nextF a) m) = ∅ := by
          apply Finset.ext
          intro m
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          simp only [transTournament, Matrix.of_apply]
          rintro ⟨h1, h2, heq⟩
          have hm := m.isLt
          have h1v : m.val ≠ k - 1 := fun e ↦ h1 (Fin.ext (by omega))
          have h2v : m.val ≠ 0 := fun e ↦ h2 (Fin.ext (by omega))
          rw [ha_eq, hnext0] at heq
          split_ifs at heq <;> norm_num at heq <;> omega
        rw [hflt]; simp
      have hdot_sym : ∑ c, M (Sum.inl (nextF a)) c * M (Sum.inl a) c = 1 := by
        simpa [mul_comm] using hdot
      have hrel := tournamentMatrix_dot_relations hT a (nextF a)
      have hrel2 := tournamentMatrix_dot_relations hT (nextF a) a
      fin_cases t <;> simp only [pairOf, hlt, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two]
      · exact ⟨by simp, by rw [hrel.2.1, hdot]⟩
      · exact ⟨by simp, by rw [hrel2.2.2, hdot_sym]⟩
      · exact ⟨by simp, by rw [hrel.2.2, hdot]⟩
      · exact ⟨by simp, by rw [hrel2.2.1, hdot_sym]⟩
  have hinj : Function.Injective pairOf := by
    rintro ⟨a₁, t₁⟩ ⟨a₂, t₂⟩ hEq
    have hno_swap : ∀ x y : Fin k, x = nextF y → nextF x = y → False := by
      intro x y h1 h2
      have hx := x.isLt; have hy := y.isLt
      have h1v := congr_arg Fin.val h1
      have h2v := congr_arg Fin.val h2
      by_cases c1 : x.val + 1 < k <;> by_cases c2 : y.val + 1 < k
      · rw [hnext_val_lt x c1] at h2v; rw [hnext_val_lt y c2] at h1v; omega
      · rw [hnext_val_lt x c1] at h2v; rw [hnext_val_last y c2] at h1v; omega
      · rw [hnext_val_last x c1] at h2v; rw [hnext_val_lt y c2] at h1v; omega
      · rw [hnext_val_last x c1] at h2v; rw [hnext_val_last y c2] at h1v; omega
    by_cases h1 : a₁.val + 1 < k <;> by_cases h2 : a₂.val + 1 < k
    · fin_cases t₁ <;> fin_cases t₂ <;>
        simp only [pairOf, h1, h2, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two,
          Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, false_and] at hEq
      · exact Prod.ext hEq.1 rfl
      · exact False.elim (hno_swap a₁ a₂ hEq.1 hEq.2)
      · exact False.elim (hno_swap a₂ a₁ hEq.1.symm hEq.2.symm)
      · exact Prod.ext (hnext_inj hEq.1) rfl
      · exact Prod.ext hEq.1 rfl
      · exact False.elim (hno_swap a₁ a₂ hEq.1 hEq.2)
      · exact False.elim (hno_swap a₂ a₁ hEq.1.symm hEq.2.symm)
      · exact Prod.ext (hnext_inj hEq.1) rfl
    · fin_cases t₁ <;> fin_cases t₂ <;>
        simp only [pairOf, h1, h2, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two,
          Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, false_and] at hEq
    · fin_cases t₁ <;> fin_cases t₂ <;>
        simp only [pairOf, h1, h2, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two,
          Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, false_and] at hEq
    · have haeq : a₁ = a₂ := Fin.ext (by have := a₁.isLt; have := a₂.isLt; omega)
      subst haeq
      fin_cases t₁ <;> fin_cases t₂ <;>
        simp only [pairOf, h1, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two,
          Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, false_and] at hEq
      · rfl
      · exact absurd hEq.1 (hnext_ne a₁)
      · rfl
      · exact absurd hEq.1 (hnext_ne a₁).symm
      · exact absurd hEq.1 (hnext_ne a₁)
      · rfl
      · exact absurd hEq.1 (hnext_ne a₁).symm
      · rfl
  have hcard : Fintype.card (Fin k × Fin 4) ≤
      rowIPCount (tournamentMatrix (transTournament k)) ((k : ℝ) - 1) := by
    unfold rowIPCount
    have hsub : Finset.univ.image pairOf ⊆
        Finset.univ.offDiag.filter (fun p ↦ (∑ c, M p.1 c * M p.2 c) = (k : ℝ) - 1) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨z, _, rfl⟩
      exact hmem z
    calc Fintype.card (Fin k × Fin 4)
        = (Finset.univ.image pairOf).card := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
      _ ≤ _ := Finset.card_le_card hsub
  simpa [mul_comm] using hcard

/-- Exact characterization: for any tournament T on Fin k (k >= 4), an off-diagonal pair of rows
in M(T) has inner product k - 1 iff its Fin k indices (i, j) are distinct and either agree on all
other vertices or disagree on all other vertices. -/
lemma tournament_rowIPCount_bound {k : ℕ} (hk : 4 ≤ k) {T : Matrix (Fin k) (Fin k) ℝ}
    (hT : IsTournament T)
    (hbound : ((Finset.univ.offDiag : Finset (Fin k × Fin k)).filter fun p ↦
      (∀ m : Fin k, m ≠ p.1 → m ≠ p.2 → T p.1 m = T p.2 m) ∨
      (∀ m : Fin k, m ≠ p.1 → m ≠ p.2 → T p.1 m ≠ T p.2 m)).card < 2 * k) :
    rowIPCount (tournamentMatrix T) ((k : ℝ) - 1) < 4 * k := by
  classical
  let M := tournamentMatrix T
  let good : Finset (Fin k × Fin k) :=
    Finset.univ.offDiag.filter fun p ↦
      (∀ m : Fin k, m ≠ p.1 → m ≠ p.2 → T p.1 m = T p.2 m) ∨
      (∀ m : Fin k, m ≠ p.1 → m ≠ p.2 → T p.1 m ≠ T p.2 m)
  let targetSet :=
    (Finset.univ.offDiag : Finset ((Fin k ⊕ Fin k) × (Fin k ⊕ Fin k))).filter
      fun p ↦ (∑ c, M p.1 c * M p.2 c) = (k : ℝ) - 1
  let toGood : (Fin k ⊕ Fin k) × (Fin k ⊕ Fin k) → (Fin k × Fin k) × Bool := fun ⟨x, y⟩ ↦
    match x, y with
    | Sum.inl i, Sum.inl j => ((i, j), false)
    | Sum.inr i, Sum.inr j => ((i, j), true)
    | Sum.inl i, Sum.inr j => ((i, j), false)
    | Sum.inr i, Sum.inl j => ((i, j), true)
  have hmaps : ∀ p ∈ targetSet, toGood p ∈ good ×ˢ (Finset.univ : Finset Bool) := by
    intro ⟨x, y⟩ hp
    simp only [targetSet, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and] at hp
    have hdot_iff : ∀ (i j : Fin k) (hij : i ≠ j),
        ((∑ c, M (Sum.inl i) c * M (Sum.inl j) c) = (k : ℝ) - 1 →
          ∀ m : Fin k, m ≠ i → m ≠ j → T i m = T j m) ∧
        ((∑ c, M (Sum.inl i) c * M (Sum.inl j) c) = 1 →
          ∀ m : Fin k, m ≠ i → m ≠ j → T i m ≠ T j m) := by
      intro i j hij
      dsimp only [M]
      rw [tournamentMatrix_inl_dot hT hij]
      let A := Finset.univ.filter fun m : Fin k ↦ m ≠ i ∧ m ≠ j ∧ T i m = T j m
      let E := (Finset.univ.erase i).erase j
      have hAE : A ⊆ E := by
        intro m hm
        simp only [A, E, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and,
          and_true] at hm ⊢
        exact ⟨hm.2.1, hm.1⟩
      have hEcard : E.card = k - 2 := by
        simp [E, Finset.card_erase_of_mem, hij.symm]; omega
      constructor
      · intro hval m hmi hmj
        have hAcard : A.card = k - 2 := by
          have hcast : (A.card : ℝ) = ((k - 2 : ℕ) : ℝ) := by
            rw [Nat.cast_sub (by omega : 2 ≤ k)]; norm_num; linarith
          exact Nat.cast_injective hcast
        have hEq : A = E := Finset.eq_of_subset_of_card_le hAE (by omega)
        have hmE : m ∈ E := by simp [E, hmi, hmj]
        rw [← hEq] at hmE
        exact (Finset.mem_filter.mp hmE).2.2.2
      · intro hval m hmi hmj hEqT
        have hAcard : A.card = 0 := by
          have hcast : (A.card : ℝ) = 0 := by linarith
          exact Nat.cast_eq_zero.mp hcast
        have hmA : m ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ m, hmi, hmj, hEqT⟩
        have hpos : 0 < A.card := Finset.card_pos.mpr ⟨m, hmA⟩
        omega
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        have hij : i ≠ j := fun h ↦ hp.1 (by rw [h])
        simp only [toGood, Finset.mem_product, Finset.mem_univ, and_true, good,
          Finset.mem_filter, Finset.mem_offDiag, true_and]
        exact ⟨hij, Or.inl ((hdot_iff i j hij).1 hp.2)⟩
      | inr j =>
        have hij : i ≠ j := by
          intro h; subst h
          have hzero : ∑ c, M (Sum.inl i) c * M (Sum.inr i) c = 0 := by
            apply Finset.sum_eq_zero; intro c _
            dsimp only [M]
            rw [tournamentMatrix_row_comp hT i c]
            rcases tournamentMatrix_zero_one hT (Sum.inl i) c with h0 | h1
            · simp [h0]
            · simp [h1]
          have h0k : (0 : ℝ) = (k : ℝ) - 1 := hzero.symm.trans hp.2
          have hkr : (k : ℝ) = (1 : ℝ) := by linarith
          have hk1 : k = 1 := by exact_mod_cast hkr
          omega
        have hrel := (tournamentMatrix_dot_relations hT i j).2.1
        have hdot1 : ∑ c, M (Sum.inl i) c * M (Sum.inl j) c = 1 := by
          dsimp only [M] at hp ⊢; linarith [hp.2, hrel]
        simp only [toGood, Finset.mem_product, Finset.mem_univ, and_true, good,
          Finset.mem_filter, Finset.mem_offDiag, true_and]
        exact ⟨hij, Or.inr ((hdot_iff i j hij).2 hdot1)⟩
    | inr i =>
      cases y with
      | inl j =>
        have hij : i ≠ j := by
          intro h; subst h
          have hzero : ∑ c, M (Sum.inr i) c * M (Sum.inl i) c = 0 := by
            apply Finset.sum_eq_zero; intro c _
            dsimp only [M]
            rw [tournamentMatrix_row_comp hT i c]
            rcases tournamentMatrix_zero_one hT (Sum.inl i) c with h0 | h1
            · simp [h0]
            · simp [h1]
          have h0k : (0 : ℝ) = (k : ℝ) - 1 := hzero.symm.trans hp.2
          have hkr : (k : ℝ) = (1 : ℝ) := by linarith
          have hk1 : k = 1 := by exact_mod_cast hkr
          omega
        have hrel := (tournamentMatrix_dot_relations hT i j).2.2
        have hdot1 : ∑ c, M (Sum.inl i) c * M (Sum.inl j) c = 1 := by
          dsimp only [M] at hp ⊢; linarith [hp.2, hrel]
        simp only [toGood, Finset.mem_product, Finset.mem_univ, and_true, good,
          Finset.mem_filter, Finset.mem_offDiag, true_and]
        exact ⟨hij, Or.inr ((hdot_iff i j hij).2 hdot1)⟩
      | inr j =>
        have hij : i ≠ j := fun h ↦ hp.1 (by rw [h])
        have hrel := (tournamentMatrix_dot_relations hT i j).1
        have hdotk : ∑ c, M (Sum.inl i) c * M (Sum.inl j) c = (k : ℝ) - 1 := by
          dsimp only [M] at hp ⊢; linarith [hp.2, hrel]
        simp only [toGood, Finset.mem_product, Finset.mem_univ, and_true, good,
          Finset.mem_filter, Finset.mem_offDiag, true_and]
        exact ⟨hij, Or.inl ((hdot_iff i j hij).1 hdotk)⟩
  have hinj : Set.InjOn toGood ↑targetSet := by
    intro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ hEq
    simp only [Finset.mem_coe, targetSet, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ,
      true_and] at hp₁ hp₂
    cases x₁ <;> cases y₁ <;> cases x₂ <;> cases y₂ <;>
      simp only [toGood, Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, and_false,
        and_true] at hEq
    all_goals try (rcases hEq with ⟨rfl, rfl⟩; rfl)
    · rename_i i₁ j₁ i₂ j₂
      rcases hEq with ⟨rfl, rfl⟩
      have hrel := (tournamentMatrix_dot_relations hT i₁ j₁).2.1
      have hkr : (k : ℝ) = (2 : ℝ) := by dsimp only [M] at hp₁ hp₂; linarith [hp₁.2, hp₂.2, hrel]
      have hk2 : k = 2 := by exact_mod_cast hkr
      omega
    · rename_i i₁ j₁ i₂ j₂
      rcases hEq with ⟨rfl, rfl⟩
      have hrel := (tournamentMatrix_dot_relations hT i₁ j₁).2.1
      have hkr : (k : ℝ) = (2 : ℝ) := by dsimp only [M] at hp₁ hp₂; linarith [hp₁.2, hp₂.2, hrel]
      have hk2 : k = 2 := by exact_mod_cast hkr
      omega
    · rename_i i₁ j₁ i₂ j₂
      rcases hEq with ⟨rfl, rfl⟩
      have hrel1 := (tournamentMatrix_dot_relations hT i₁ j₁).1
      have hrel2 := (tournamentMatrix_dot_relations hT i₁ j₁).2.2
      have hkr : (k : ℝ) = (2 : ℝ) := by
        dsimp only [M] at hp₁ hp₂; linarith [hp₁.2, hp₂.2, hrel1, hrel2]
      have hk2 : k = 2 := by exact_mod_cast hkr
      omega
    · rename_i i₁ j₁ i₂ j₂
      rcases hEq with ⟨rfl, rfl⟩
      have hrel1 := (tournamentMatrix_dot_relations hT i₁ j₁).1
      have hrel2 := (tournamentMatrix_dot_relations hT i₁ j₁).2.2
      have hkr : (k : ℝ) = (2 : ℝ) := by
        dsimp only [M] at hp₁ hp₂; linarith [hp₁.2, hp₂.2, hrel1, hrel2]
      have hk2 : k = 2 := by exact_mod_cast hkr
      omega
  have hcard : targetSet.card ≤ (good ×ˢ (Finset.univ : Finset Bool)).card :=
    Finset.card_le_card_of_injOn toGood hmaps hinj
  rw [Finset.card_product, Finset.card_univ, Fintype.card_bool] at hcard
  have hEqRC : rowIPCount (tournamentMatrix T) ((k : ℝ) - 1) = targetSet.card := by
    unfold rowIPCount; rfl
  have hg : good.card < 2 * k := hbound
  omega

/-- For T*_k (k >= 4), the number of ordered distinct pairs (i, j) agreeing or disagreeing on all
other vertices is strictly less than 2 * k. -/
lemma star_good_pairs_lt {k : ℕ} (hk : 4 ≤ k) :
    ((Finset.univ.offDiag : Finset (Fin k × Fin k)).filter fun p ↦
      (∀ m : Fin k, m ≠ p.1 → m ≠ p.2 → starTournament k p.1 m = starTournament k p.2 m) ∨
      (∀ m : Fin k, m ≠ p.1 → m ≠ p.2 → starTournament k p.1 m ≠ starTournament k p.2 m)).card <
    2 * k := by
  classical
  let T := starTournament k
  let good : Finset (Fin k × Fin k) :=
    Finset.univ.offDiag.filter fun p ↦
      (∀ m : Fin k, m ≠ p.1 → m ≠ p.2 → T p.1 m = T p.2 m) ∨
      (∀ m : Fin k, m ≠ p.1 → m ≠ p.2 → T p.1 m ≠ T p.2 m)
  let cycAdj : Finset (Fin k × Fin k) :=
    Finset.univ.offDiag.filter fun p ↦
      p.1.val + 1 = p.2.val ∨ p.2.val + 1 = p.1.val ∨
      (p.1.val = 0 ∧ p.2.val = k - 1) ∨ (p.2.val = 0 ∧ p.1.val = k - 1)
  have hsub : good ⊆ cycAdj := by
    intro ⟨i, j⟩ hp
    simp only [good, cycAdj, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and] at hp ⊢
    refine ⟨hp.1, ?_⟩
    have hi := i.isLt; have hj := j.isLt
    have hne : i.val ≠ j.val := fun h ↦ hp.1 (Fin.ext h)
    have hTval : ∀ a b : Fin k,
        T a b = if a.val = 1 ∧ b.val = 3 then 0
          else if a.val = 3 ∧ b.val = 1 then 1
          else if a.val < b.val then 1 else 0 := fun _ _ ↦ rfl
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨h1, h2, h3, h4⟩
    have hcase : ∀ a b : Fin k, a.val < b.val → a.val + 1 ≠ b.val → ¬ (a.val = 0 ∧ b.val = k - 1) →
        (∃ m : Fin k, m ≠ a ∧ m ≠ b ∧ T a m ≠ T b m) ∧
        (∃ m : Fin k, m ≠ a ∧ m ≠ b ∧ T a m = T b m) := by
      intro a b hab hgap hnot0k
      have ha := a.isLt; have hb := b.isLt
      constructor
      · by_cases h03 : a.val = 0 ∧ b.val = 3
        · refine ⟨⟨2, by omega⟩, fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega,
            fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega, ?_⟩
          simp [hTval, h03.1, h03.2]
        · refine ⟨⟨a.val + 1, by omega⟩, fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega,
            fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega, ?_⟩
          simp only [hTval, Fin.val_mk]
          split_ifs <;> norm_num <;> omega
      · by_cases ha0 : 0 < a.val
        · refine ⟨⟨0, by omega⟩, fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega,
            fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega, ?_⟩
          simp [hTval]
        · refine ⟨⟨k - 1, by omega⟩, fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega,
            fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega, ?_⟩
          simp only [hTval, Fin.val_mk]
          split_ifs <;> norm_num <;> omega
    rcases lt_or_gt_of_ne hne with hij | hji
    · have ⟨⟨m1, hm1a, hm1b, hneq⟩, ⟨m2, hm2a, hm2b, heq⟩⟩ :=
        hcase i j hij h1 (fun h ↦ h3 h.1 h.2)
      rcases hp.2 with hall_eq | hall_ne
      · exact hneq (hall_eq m1 hm1a hm1b)
      · exact hall_ne m2 hm2a hm2b heq
    · have ⟨⟨m1, hm1a, hm1b, hneq⟩, ⟨m2, hm2a, hm2b, heq⟩⟩ :=
        hcase j i hji h2 (fun h ↦ h4 h.1 h.2)
      rcases hp.2 with hall_eq | hall_ne
      · exact hneq (hall_eq m1 hm1b hm1a).symm
      · exact hall_ne m2 hm2b hm2a heq.symm
  have hstrict : good ⊂ cycAdj := by
    rw [Finset.ssubset_iff_of_subset hsub]
    refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_, ?_⟩
    · simp [cycAdj]
    · simp only [good, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and, not_and]
      intro _ h
      rcases h with hall_eq | hall_ne
      · have h3 := hall_eq ⟨3, by omega⟩ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        simp [T, starTournament] at h3
      · have h2 := hall_ne ⟨2, by omega⟩ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        simp [T, starTournament] at h2
  have hcyc_le : cycAdj.card ≤ 2 * k := by
    let nextF : Fin k → Fin k := fun a ↦ ⟨(a.val + 1) % k, Nat.mod_lt _ (by omega)⟩
    let S1 : Finset (Fin k × Fin k) := Finset.univ.image fun a ↦ (a, nextF a)
    let S2 : Finset (Fin k × Fin k) := Finset.univ.image fun a ↦ (nextF a, a)
    have hcov : cycAdj ⊆ S1 ∪ S2 := by
      intro ⟨i, j⟩ hp
      simp only [cycAdj, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and] at hp
      have hi := i.isLt; have hj := j.isLt
      rw [Finset.mem_union]
      rcases hp.2 with h1 | h2 | ⟨h3a, h3b⟩ | ⟨h4a, h4b⟩
      · left
        refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
        ext
        · rfl
        · simp only [nextF]; rw [Nat.mod_eq_of_lt (by omega)]; exact h1
      · right
        refine Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩
        ext
        · simp only [nextF]; rw [Nat.mod_eq_of_lt (by omega)]; exact h2
        · rfl
      · right
        refine Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩
        ext
        · simp only [nextF]; rw [show j.val + 1 = k by omega, Nat.mod_self]; omega
        · rfl
      · left
        refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
        ext
        · rfl
        · simp only [nextF]; rw [show i.val + 1 = k by omega, Nat.mod_self]; omega
    calc cycAdj.card ≤ (S1 ∪ S2).card := Finset.card_le_card hcov
      _ ≤ S1.card + S2.card := Finset.card_union_le S1 S2
      _ ≤ k + k := by
        have h1 : S1.card ≤ k := (Finset.card_image_le).trans (by simp)
        have h2 : S2.card ≤ k := (Finset.card_image_le).trans (by simp)
        omega
      _ = 2 * k := by omega
  exact lt_of_lt_of_le (Finset.card_lt_card hstrict) hcyc_le

lemma star_transpose_rowIPCount_lt {k : ℕ} (hk : 4 ≤ k) :
    rowIPCount (tournamentMatrix (starTournament k))ᵀ ((k : ℝ) - 1) < 4 * k := by
  classical
  have htr : (tournamentMatrix (starTournament k))ᵀ = tournamentMatrix (starTournament k)ᵀ := by
    ext x y
    cases x <;> cases y <;> simp [tournamentMatrix, Matrix.one_apply, eq_comm]
  rw [htr]
  have hTT : IsTournament (starTournament k)ᵀ := by
    have hT := isTournament_star k
    refine ⟨fun i j ↦ hT.1 j i, fun i ↦ hT.2.1 i, fun i j hij ↦ ?_⟩
    simpa [add_comm] using hT.2.2 j i hij.symm
  apply tournament_rowIPCount_bound hk hTT
  have hT := isTournament_star k
  have hEq :
      ((Finset.univ.offDiag : Finset (Fin k × Fin k)).filter fun p ↦
        (∀ m : Fin k, m ≠ p.1 → m ≠ p.2 → (starTournament k)ᵀ p.1 m = (starTournament k)ᵀ p.2 m) ∨
        (∀ m : Fin k, m ≠ p.1 → m ≠ p.2 → (starTournament k)ᵀ p.1 m ≠ (starTournament k)ᵀ p.2 m)) =
      ((Finset.univ.offDiag : Finset (Fin k × Fin k)).filter fun p ↦
        (∀ m : Fin k, m ≠ p.1 → m ≠ p.2 → starTournament k p.1 m = starTournament k p.2 m) ∨
        (∀ m : Fin k, m ≠ p.1 → m ≠ p.2 → starTournament k p.1 m ≠ starTournament k p.2 m)) := by
    apply Finset.ext
    rintro ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and]
    simp only [Matrix.transpose_apply]
    have hiff : ∀ m : Fin k, m ≠ i → m ≠ j →
        (starTournament k m i = starTournament k m j ↔
         starTournament k i m = starTournament k j m) := fun m hmi hmj ↦ by
      have h1 := hT.2.2 i m hmi.symm
      have h2 := hT.2.2 j m hmj.symm
      constructor <;> intro h <;> linarith
    constructor
    · rintro ⟨hij, h1 | h2⟩
      · exact ⟨hij, Or.inl fun m hmi hmj ↦ (hiff m hmi hmj).mp (h1 m hmi hmj)⟩
      · exact ⟨hij, Or.inr fun m hmi hmj hEq ↦ h2 m hmi hmj ((hiff m hmi hmj).mpr hEq)⟩
    · rintro ⟨hij, h1 | h2⟩
      · exact ⟨hij, Or.inl fun m hmi hmj ↦ (hiff m hmi hmj).mpr (h1 m hmi hmj)⟩
      · exact ⟨hij, Or.inr fun m hmi hmj hEq ↦ h2 m hmi hmj ((hiff m hmi hmj).mp hEq)⟩
  rw [hEq]
  exact star_good_pairs_lt hk

/-- MAIN THEOREM A (Resolves Open Problem 3 of Parnas-Shraibman for ALL even n = 2k >= 8):
For every k >= 4, M(T*_k) is a 2k x 2k {0,1} matrix with real rank k + 1 and
R_bin = R_bool = i = 2k, which is NOT equivalent to C_{2k}! -/
theorem not_equiv_C2k_of_ge_four {k : ℕ} (hk : 4 ≤ k) :
    ¬ MatrixEquiv (circulantC2k k) (tournamentMatrix (starTournament k)) := by
  intro heq
  have heq_tr : MatrixEquiv (tournamentMatrix (transTournament k)) (circulantC2k k) :=
    ⟨(sumEquivFin2k k).symm, (sumEquivFin2k k).symm, Or.inl fun i j ↦ by
      rw [tournamentMatrix_trans_eq_C2k, Equiv.apply_symm_apply, Equiv.apply_symm_apply]⟩
  have h1 := symIPCount_invariant heq_tr ((k : ℝ) - 1)
  have h2 := symIPCount_invariant heq ((k : ℝ) - 1)
  have hsym : symIPCount (tournamentMatrix (transTournament k)) ((k : ℝ) - 1) =
      symIPCount (tournamentMatrix (starTournament k)) ((k : ℝ) - 1) := h1.trans h2
  have hl1 : 4 * k ≤ rowIPCount (tournamentMatrix (transTournament k)) ((k : ℝ) - 1) :=
    trans_rowIPCount_ge hk
  have hl2 : 4 * k ≤ rowIPCount (tournamentMatrix (transTournament k))ᵀ ((k : ℝ) - 1) := by
    have htr_self : rowIPCount (tournamentMatrix (transTournament k)) ((k : ℝ) - 1) =
        rowIPCount (tournamentMatrix (transTournament k))ᵀ ((k : ℝ) - 1) := by
      let rev : Fin k ⊕ Fin k ≃ Fin k ⊕ Fin k :=
        Equiv.sumCongr Fin.revPerm Fin.revPerm
      have hrev : ∀ x y : Fin k ⊕ Fin k,
          tournamentMatrix (transTournament k) (rev x) (rev y) =
          (tournamentMatrix (transTournament k))ᵀ x y := by
        intro x y
        cases x with
        | inl i =>
          cases y with
          | inl j =>
            simp only [rev, Equiv.sumCongr_apply, Sum.map_inl, tournamentMatrix, transTournament,
              Matrix.fromBlocks_apply₁₁, Matrix.transpose_apply, Matrix.add_apply, Matrix.one_apply,
              Matrix.of_apply, Fin.revPerm_apply, Fin.val_rev]
            have hi := i.isLt; have hj := j.isLt
            by_cases hij : i = j
            · subst hij; simp
            · have hrev_ne : Fin.rev i ≠ Fin.rev j := fun h ↦ hij (Fin.rev_injective h)
              have hji : j ≠ i := Ne.symm hij
              simp only [hij, hji, hrev_ne, ↓reduceIte, zero_add]
              split_ifs <;> norm_num <;> omega
          | inr j =>
            simp only [rev, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, tournamentMatrix,
              transTournament, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
              Matrix.transpose_apply, Matrix.of_apply, Fin.revPerm_apply, Fin.val_rev]
            have hi := i.isLt; have hj := j.isLt
            split_ifs <;> norm_num <;> omega
        | inr i =>
          cases y with
          | inl j =>
            simp only [rev, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, tournamentMatrix,
              transTournament, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
              Matrix.transpose_apply, Matrix.of_apply, Fin.revPerm_apply, Fin.val_rev]
            have hi := i.isLt; have hj := j.isLt
            split_ifs <;> norm_num <;> omega
          | inr j =>
            simp only [rev, Equiv.sumCongr_apply, Sum.map_inr, tournamentMatrix, transTournament,
              Matrix.fromBlocks_apply₂₂, Matrix.transpose_apply, Matrix.add_apply, Matrix.one_apply,
              Matrix.of_apply, Fin.revPerm_apply, Fin.val_rev]
            have hi := i.isLt; have hj := j.isLt
            by_cases hij : i = j
            · subst hij; simp
            · have hrev_ne : Fin.rev i ≠ Fin.rev j := fun h ↦ hij (Fin.rev_injective h)
              have hji : j ≠ i := Ne.symm hij
              simp only [hij, hji, hrev_ne, ↓reduceIte, zero_add]
              split_ifs <;> norm_num <;> omega
      exact rowIPCount_perm rev rev hrev ((k : ℝ) - 1)
    omega
  have hr1 : rowIPCount (tournamentMatrix (starTournament k)) ((k : ℝ) - 1) < 4 * k :=
    tournament_rowIPCount_bound hk (isTournament_star k) (star_good_pairs_lt hk)
  have hr2 : rowIPCount (tournamentMatrix (starTournament k))ᵀ ((k : ℝ) - 1) < 4 * k :=
    star_transpose_rowIPCount_lt hk
  unfold symIPCount at hsym
  omega

/-! ## 5. Part B — The Sparse Non-Tournament Bordering Family N_{2m+2} (ALL m >= 3) -/

/-- Row vector a = e_0 - e_1 + e_2 in R^{2m} (for m >= 3). -/
def borderA (m : ℕ) : Fin (2 * m) → ℝ :=
  fun i ↦ if i.val = 0 then 1 else if i.val = 1 then -1 else if i.val = 2 then 1 else 0

/-- Column vector b = e_1 - e_0 + e_{m+2} in R^{2m} (for m >= 3). -/
def borderB (m : ℕ) : Fin (2 * m) → ℝ :=
  fun j ↦ if j.val = 0 then -1 else if j.val = 1 then 1 else if j.val = m + 2 then 1 else 0

/-- Block matrix N_{2m+2} on Fin (2 * m) ⊕ Fin 2:
    [[ C_{2m},      v, 0 ],
     [ u^T,         0, 1 ],
     [ 0,           1, 1 ]]
where u^T = a^T C_{2m} and v = C_{2m} b. -/
def borderingMatrix (m : ℕ) : Matrix (Fin (2 * m) ⊕ Fin 2) (Fin (2 * m) ⊕ Fin 2) ℝ :=
  let C := circulantC2k m
  let P : Matrix (Fin 2) (Fin (2 * m)) ℝ :=
    Matrix.of fun r i ↦ if r.val = 0 then borderA m i else 0
  let Q : Matrix (Fin (2 * m)) (Fin 2) ℝ :=
    Matrix.of fun j c ↦ if c.val = 0 then borderB m j else 0
  let D : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun r c ↦ if r.val = 0 ∧ c.val = 0 then 0 else 1
  Matrix.fromBlocks C (C * Q) (P * C) D

lemma border_u_val {m : ℕ} (hm : 3 ≤ m) (j : Fin (2 * m)) :
    (∑ i : Fin (2 * m), borderA m i * circulantC2k m i j) =
    if j.val = 0 ∨ (2 ≤ j.val ∧ j.val < m) ∨ j.val = m + 1 then 1 else 0 := by
  have hsum :
      (∑ i : Fin (2 * m), borderA m i * circulantC2k m i j) =
      circulantC2k m ⟨0, by omega⟩ j - circulantC2k m ⟨1, by omega⟩ j +
      circulantC2k m ⟨2, by omega⟩ j := by
    have h0 : (⟨0, by omega⟩ : Fin (2 * m)) ∈ Finset.univ := Finset.mem_univ _
    rw [← Finset.add_sum_erase _ _ h0]
    have h1 : (⟨1, by omega⟩ : Fin (2 * m)) ∈ Finset.univ.erase ⟨0, by omega⟩ := by
      simp [Fin.ext_iff]
    rw [← Finset.add_sum_erase _ _ h1]
    have h2 : (⟨2, by omega⟩ : Fin (2 * m)) ∈
        (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩ := by
      simp [Fin.ext_iff]
    rw [← Finset.add_sum_erase _ _ h2]
    have hrest :
        ∑ i ∈ ((Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩).erase ⟨2, by omega⟩,
          borderA m i * circulantC2k m i j = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
      have hne2 : i.val ≠ 2 := fun h ↦ hi.1 (Fin.ext h)
      have hne1 : i.val ≠ 1 := fun h ↦ hi.2.1 (Fin.ext h)
      have hne0 : i.val ≠ 0 := fun h ↦ hi.2.2 (Fin.ext h)
      simp [borderA, hne0, hne1, hne2]
    rw [hrest, add_zero]
    simp [borderA]; ring
  rw [hsum]
  simp only [circulantC2k, Matrix.of_apply]
  have hj := j.isLt
  have hm0 : (j.val + 2 * m - 0) % (2 * m) = j.val := by
    rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  have hm1 : (j.val + 2 * m - 1) % (2 * m) = if j.val = 0 then 2 * m - 1 else j.val - 1 := by
    split_ifs with h0
    · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
    · rw [show j.val + 2 * m - 1 = (j.val - 1) + 2 * m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
  have hm2 : (j.val + 2 * m - 2) % (2 * m) = if j.val < 2 then j.val + 2 * m - 2 else j.val - 2 := by
    split_ifs with h2
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [show j.val + 2 * m - 2 = (j.val - 2) + 2 * m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
  rw [hm0, hm1, hm2]
  split_ifs <;> norm_num <;> omega

lemma border_v_val {m : ℕ} (hm : 3 ≤ m) (i : Fin (2 * m)) :
    (∑ j : Fin (2 * m), circulantC2k m i j * borderB m j) =
    if i.val = 1 ∨ (3 ≤ i.val ∧ i.val ≤ m) ∨ i.val = m + 2 then 1 else 0 := by
  have hsum :
      (∑ j : Fin (2 * m), circulantC2k m i j * borderB m j) =
      -circulantC2k m i ⟨0, by omega⟩ + circulantC2k m i ⟨1, by omega⟩ +
      circulantC2k m i ⟨m + 2, by omega⟩ := by
    have h0 : (⟨0, by omega⟩ : Fin (2 * m)) ∈ Finset.univ := Finset.mem_univ _
    rw [← Finset.add_sum_erase _ _ h0]
    have h1 : (⟨1, by omega⟩ : Fin (2 * m)) ∈ Finset.univ.erase ⟨0, by omega⟩ := by
      simp [Fin.ext_iff]
    rw [← Finset.add_sum_erase _ _ h1]
    have h2 : (⟨m + 2, by omega⟩ : Fin (2 * m)) ∈
        (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩ := by
      simp [Fin.ext_iff]
    rw [← Finset.add_sum_erase _ _ h2]
    have hrest :
        ∑ j ∈ ((Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩).erase ⟨m + 2, by omega⟩,
          circulantC2k m i j * borderB m j = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
      have hnem : j.val ≠ m + 2 := fun h ↦ hj.1 (Fin.ext h)
      have hne1 : j.val ≠ 1 := fun h ↦ hj.2.1 (Fin.ext h)
      have hne0 : j.val ≠ 0 := fun h ↦ hj.2.2 (Fin.ext h)
      simp [borderB, hne0, hne1, hnem]
    rw [hrest, add_zero]
    simp only [borderB]
    have hm2_0 : m + 2 ≠ 0 := by omega
    have hm2_1 : m + 2 ≠ 1 := by omega
    simp [hm2_0, hm2_1]; ring
  rw [hsum]
  simp only [circulantC2k, Matrix.of_apply]
  have hi := i.isLt
  have hm0 : (0 + 2 * m - i.val) % (2 * m) = if i.val = 0 then 0 else 2 * m - i.val := by
    split_ifs with h0
    · simp [h0]
    · rw [zero_add, Nat.mod_eq_of_lt (by omega)]
  have hm1 : (1 + 2 * m - i.val) % (2 * m) = if i.val ≤ 1 then 1 - i.val else 1 + 2 * m - i.val := by
    split_ifs with h1
    · rw [show 1 + 2 * m - i.val = (1 - i.val) + 2 * m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  have hm2 : (m + 2 + 2 * m - i.val) % (2 * m) =
      if i.val ≤ m + 2 then m + 2 - i.val else m + 2 + 2 * m - i.val := by
    split_ifs with h2
    · rw [show m + 2 + 2 * m - i.val = (m + 2 - i.val) + 2 * m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [hm0, hm1, hm2]
  split_ifs <;> norm_num <;> omega

/-- Schur scalar a^T C_{2m} b = -1 for all m >= 3. -/
lemma border_schur_scalar {m : ℕ} (hm : 3 ≤ m) :
    (∑ j : Fin (2 * m), (∑ i : Fin (2 * m), borderA m i * circulantC2k m i j) * borderB m j) =
    -1 := by
  simp_rw [border_u_val hm]
  have h0 : (⟨0, by omega⟩ : Fin (2 * m)) ∈ Finset.univ := Finset.mem_univ _
  rw [← Finset.add_sum_erase _ _ h0]
  have h1 : (⟨1, by omega⟩ : Fin (2 * m)) ∈ Finset.univ.erase ⟨0, by omega⟩ := by
    simp [Fin.ext_iff]
  rw [← Finset.add_sum_erase _ _ h1]
  have h2 : (⟨m + 2, by omega⟩ : Fin (2 * m)) ∈
      (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩ := by
    simp [Fin.ext_iff]
  rw [← Finset.add_sum_erase _ _ h2]
  have hrest :
      ∑ j ∈ ((Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩).erase ⟨m + 2, by omega⟩,
        (if j.val = 0 ∨ 2 ≤ j.val ∧ j.val < m ∨ j.val = m + 1 then (1 : ℝ) else 0) * borderB m j =
      0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
    have hnem : j.val ≠ m + 2 := fun h ↦ hj.1 (Fin.ext h)
    have hne1 : j.val ≠ 1 := fun h ↦ hj.2.1 (Fin.ext h)
    have hne0 : j.val ≠ 0 := fun h ↦ hj.2.2 (Fin.ext h)
    simp [borderB, hne0, hne1, hnem]
  rw [hrest, add_zero]
  have hm2_0 : ¬ (m + 2 = 0) := by omega
  have hm2_1 : ¬ (m + 2 = 1) := by omega
  have hm2_lt : ¬ (m + 2 < m) := by omega
  have hm2_m1 : ¬ (m + 2 = m + 1) := by omega
  have hm0 : ¬ (m = 0) := by omega
  simp only [borderB, Fin.val_zero, Fin.val_one, hm0, hm2_0, hm2_1, hm2_lt, hm2_m1]
  norm_num
  exact hm0

theorem borderingMatrix_zero_one {m : ℕ} (hm : 3 ≤ m) : IsZeroOne (borderingMatrix m) := by
  intro x y
  cases x with
  | inl i =>
    cases y with
    | inl j =>
      simp only [borderingMatrix, Matrix.fromBlocks_apply₁₁, circulantC2k, Matrix.of_apply]
      split_ifs <;> simp
    | inr c =>
      simp only [borderingMatrix, Matrix.fromBlocks_apply₁₂, Matrix.mul_apply, Matrix.of_apply]
      by_cases hc : c.val = 0
      · simp only [hc, ↓reduceIte, border_v_val hm i]; split_ifs <;> simp
      · simp [hc]
  | inr r =>
    cases y with
    | inl j =>
      simp only [borderingMatrix, Matrix.fromBlocks_apply₂₁, Matrix.mul_apply, Matrix.of_apply]
      by_cases hr : r.val = 0
      · simp only [hr, ↓reduceIte, border_u_val hm j]; split_ifs <;> simp
      · simp [hr]
    | inr c =>
      simp only [borderingMatrix, Matrix.fromBlocks_apply₂₂, Matrix.of_apply]
      split_ifs <;> simp

/-- Explicit isolation set of size 2m + 2 in N_{2m+2}:
first 2m diagonal entries + (inr 0, inr 1) + (inr 1, inr 0). -/
def borderIsoSet (m : ℕ) : Finset ((Fin (2 * m) ⊕ Fin 2) × (Fin (2 * m) ⊕ Fin 2)) :=
  (Finset.univ.image fun i : Fin (2 * m) ↦ (Sum.inl i, Sum.inl i)) ∪
  {(Sum.inr 0, Sum.inr 1), (Sum.inr 1, Sum.inr 0)}

lemma card_borderIsoSet (m : ℕ) : (borderIsoSet m).card = 2 * m + 2 := by
  rw [borderIsoSet, Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ (fun a b h ↦ Sum.inl.inj (Prod.mk.inj h).1),
        Finset.card_univ, Fintype.card_fin, Finset.card_pair (by simp)]
  · rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨i, _, rfl⟩
    simp at hp2

theorem borderingMatrix_isolation {m : ℕ} (hm : 3 ≤ m) :
    IsIsolationSet (borderingMatrix m) (borderIsoSet m) := by
  have hC_iso := tournamentMatrix_diag_isolation (isTournament_trans m)
  constructor
  · intro p hp
    simp only [borderIsoSet, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with ⟨i, rfl⟩ | rfl | rfl
    · simp only [borderingMatrix, Matrix.fromBlocks_apply₁₁, circulantC2k, Matrix.of_apply]
      have : (i.val + 2 * m - i.val) % (2 * m) = 0 := by
        rw [show i.val + 2 * m - i.val = 2 * m by omega, Nat.mod_self]
      rw [this]; simp [show 0 < m by omega]
    · simp [borderingMatrix]
    · simp [borderingMatrix]
  · intro p hp q hq hpq
    simp only [borderIsoSet, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with ⟨i, rfl⟩ | rfl | rfl <;> rcases hq with ⟨j, rfl⟩ | rfl | rfl
    · have hij : i ≠ j := fun h ↦ hpq (by rw [h])
      refine ⟨fun h ↦ hij (Sum.inl.inj h), fun h ↦ hij (Sum.inl.inj h), ?_⟩
      rintro ⟨h1, h2⟩
      let xi := (sumEquivFin2k m).symm i
      let xj := (sumEquivFin2k m).symm j
      have hne : xi ≠ xj := fun h ↦ hij ((sumEquivFin2k m).symm.injective h)
      have hno := (hC_iso.2 (xi, xi) (Finset.mem_image.mpr ⟨xi, Finset.mem_univ _, rfl⟩)
        (xj, xj) (Finset.mem_image.mpr ⟨xj, Finset.mem_univ _, rfl⟩)
        (fun h ↦ hne (Prod.mk.inj h).1)).2.2
      simp only [borderingMatrix, Matrix.fromBlocks_apply₁₁] at h1 h2
      have h1' : tournamentMatrix (transTournament m) xi xj = 1 := by
        rw [tournamentMatrix_trans_eq_C2k, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact h1
      have h2' : tournamentMatrix (transTournament m) xj xi = 1 := by
        rw [tournamentMatrix_trans_eq_C2k, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact h2
      exact hno ⟨h1', h2'⟩
    · refine ⟨by simp, by simp, ?_⟩
      rintro ⟨h1, _⟩
      simp [borderingMatrix, Matrix.mul_apply] at h1
    · refine ⟨by simp, by simp, ?_⟩
      rintro ⟨_, h2⟩
      simp [borderingMatrix, Matrix.mul_apply] at h2
    · refine ⟨by simp, by simp, ?_⟩
      rintro ⟨_, h2⟩
      simp [borderingMatrix, Matrix.mul_apply] at h2
    · exact absurd rfl hpq
    · refine ⟨by simp, by simp, ?_⟩
      rintro ⟨h1, _⟩
      simp [borderingMatrix] at h1
    · refine ⟨by simp, by simp, ?_⟩
      rintro ⟨h1, _⟩
      simp [borderingMatrix, Matrix.mul_apply] at h1
    · refine ⟨by simp, by simp, ?_⟩
      rintro ⟨_, h2⟩
      simp [borderingMatrix] at h2
    · exact absurd rfl hpq

/-- MAIN THEOREM B1: For EVERY m >= 3, N_{2m+2} has exact real rank m + 2 = 1 + (2m+2)/2. -/
theorem borderingMatrix_rank {m : ℕ} (hm : 3 ≤ m) : (borderingMatrix m).rank = m + 2 := by
  let C := circulantC2k m
  let P : Matrix (Fin 2) (Fin (2 * m)) ℝ :=
    Matrix.of fun r i ↦ if r.val = 0 then borderA m i else 0
  let Q : Matrix (Fin (2 * m)) (Fin 2) ℝ :=
    Matrix.of fun j c ↦ if c.val = 0 then borderB m j else 0
  let D : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun r c ↦ if r.val = 0 ∧ c.val = 0 then 0 else 1
  let L : Matrix (Fin (2 * m) ⊕ Fin 2) (Fin (2 * m) ⊕ Fin 2) ℝ :=
    Matrix.fromBlocks 1 0 (-P) 1
  let R : Matrix (Fin (2 * m) ⊕ Fin 2) (Fin (2 * m) ⊕ Fin 2) ℝ :=
    Matrix.fromBlocks 1 (-Q) 0 1
  have hL_unit : IsUnit L := by
    refine ⟨⟨L, Matrix.fromBlocks 1 0 P 1, ?_, ?_⟩, rfl⟩
    · rw [Matrix.fromBlocks_multiply]
      simp [Matrix.fromBlocks_one]
    · rw [Matrix.fromBlocks_multiply]
      simp [Matrix.fromBlocks_one]
  have hR_unit : IsUnit R := by
    refine ⟨⟨R, Matrix.fromBlocks 1 Q 0 1, ?_, ?_⟩, rfl⟩
    · rw [Matrix.fromBlocks_multiply]
      simp [Matrix.fromBlocks_one]
    · rw [Matrix.fromBlocks_multiply]
      simp [Matrix.fromBlocks_one]
  let J2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  have hblock : L * borderingMatrix m * R = Matrix.fromBlocks C 0 0 J2 := by
    have hN : borderingMatrix m = Matrix.fromBlocks C (C * Q) (P * C) D := rfl
    rw [hN]
    simp only [L, R, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
      Matrix.mul_zero, add_zero, zero_add]
    congr 1
    · ext i c; simp
    · ext r j; simp
    · have hPQ : (-P * C + P * C) * -Q + (-P * (C * Q) + D) = D - P * (C * Q) := by
        rw [Matrix.neg_mul, neg_add_cancel, Matrix.zero_mul, zero_add, add_comm, Matrix.neg_mul,
          sub_eq_add_neg]
      rw [hPQ]
      ext r c
      simp only [J2, D, P, Q, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply]
      fin_cases r <;> fin_cases c
      · simp only [Fin.val_zero, ↓reduceIte, and_self, zero_sub, mul_ite, mul_zero]
        have hsc := border_schur_scalar hm
        have hswap :
            (∑ x : Fin (2 * m), borderA m x * ∑ x_1 : Fin (2 * m), C x x_1 * borderB m x_1) =
            ∑ j : Fin (2 * m), (∑ i : Fin (2 * m), borderA m i * C i j) * borderB m j := by
          simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
        rw [hswap]
        linarith
      · simp
      · simp
      · simp
  have hCrk : C.rank = m + 1 := by
    have hre : C = Matrix.reindex (sumEquivFin2k m) (sumEquivFin2k m)
        (tournamentMatrix (transTournament m)) := by
      ext i j
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [tournamentMatrix_trans_eq_C2k, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [hre, Matrix.rank_reindex, tournamentMatrix_rank (by omega) (isTournament_trans m)]
  calc (borderingMatrix m).rank
      = (L * borderingMatrix m * R).rank := by
        rw [rank_mul_eq_left_of_isUnit _ hR_unit, rank_mul_eq_right_of_isUnit hL_unit]
    _ = (Matrix.fromBlocks C 0 0 J2).rank := by rw [hblock]
    _ = C.rank + J2.rank := rank_fromBlocks_zero C J2
    _ = (m + 1) + 1 := by rw [hCrk, rank_allOnes (by omega)]
    _ = m + 2 := by omega

/-- MAIN THEOREM B2: For EVERY m >= 3 and EVERY tournament T on Fin (m + 1),
N_{2m+2} is NOT equivalent (under row/col perm & transpose) to M(T)!
Proof: row (inr 1) of N_{2m+2} has sum 2, whereas every row AND column of M(T) has sum m + 1 >= 4. -/
theorem borderingMatrix_not_equiv_tournament {m : ℕ} (hm : 3 ≤ m)
    {T : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hT : IsTournament T) :
    ¬ MatrixEquiv (borderingMatrix m) (tournamentMatrix T) := by
  rintro ⟨σ, τ, hdir | htr⟩
  · let i0 : Fin (m + 1) ⊕ Fin (m + 1) := σ.symm (Sum.inr 1)
    have hMT := tournamentMatrix_row_sum hT i0
    have hN : ∑ y : Fin (2 * m) ⊕ Fin 2, borderingMatrix m (Sum.inr 1) y = 2 := by
      rw [Fintype.sum_sum_type]
      have hleft : ∑ j : Fin (2 * m), borderingMatrix m (Sum.inr 1) (Sum.inl j) = 0 := by
        apply Finset.sum_eq_zero; intro j _
        simp [borderingMatrix, Matrix.mul_apply]
      have hright : ∑ c : Fin 2, borderingMatrix m (Sum.inr 1) (Sum.inr c) = 2 := by
        rw [Fin.sum_univ_two]; simp [borderingMatrix]; norm_num
      linarith
    have heq_sum :
        (∑ y : Fin (m + 1) ⊕ Fin (m + 1), tournamentMatrix T i0 y) =
        (∑ y : Fin (2 * m) ⊕ Fin 2, borderingMatrix m (Sum.inr 1) y) := by
      refine Fintype.sum_equiv τ (fun y ↦ tournamentMatrix T i0 y)
        (fun y ↦ borderingMatrix m (Sum.inr 1) y) (fun y ↦ ?_)
      rw [← hdir i0 y, show σ i0 = Sum.inr 1 from σ.apply_symm_apply _]
    have hm1 : ((m + 1 : ℕ) : ℝ) = (2 : ℝ) := by linarith
    have : m + 1 = 2 := by exact_mod_cast hm1
    omega
  · let j0 : Fin (m + 1) ⊕ Fin (m + 1) := σ.symm (Sum.inr 1)
    have hMT := tournamentMatrix_col_sum hT j0
    have hN : ∑ y : Fin (2 * m) ⊕ Fin 2, borderingMatrix m (Sum.inr 1) y = 2 := by
      rw [Fintype.sum_sum_type]
      have hleft : ∑ j : Fin (2 * m), borderingMatrix m (Sum.inr 1) (Sum.inl j) = 0 := by
        apply Finset.sum_eq_zero; intro j _
        simp [borderingMatrix, Matrix.mul_apply]
      have hright : ∑ c : Fin 2, borderingMatrix m (Sum.inr 1) (Sum.inr c) = 2 := by
        rw [Fin.sum_univ_two]; simp [borderingMatrix]; norm_num
      linarith
    have heq_sum :
        (∑ x : Fin (m + 1) ⊕ Fin (m + 1), tournamentMatrix T x j0) =
        (∑ y : Fin (2 * m) ⊕ Fin 2, borderingMatrix m (Sum.inr 1) y) := by
      refine Fintype.sum_equiv τ (fun x ↦ tournamentMatrix T x j0)
        (fun y ↦ borderingMatrix m (Sum.inr 1) y) (fun x ↦ ?_)
      rw [← htr x j0, show σ j0 = Sum.inr 1 from σ.apply_symm_apply _]
    have hm1 : ((m + 1 : ℕ) : ℝ) = (2 : ℝ) := by linarith
    have : m + 1 = 2 := by exact_mod_cast hm1
    omega

end ParnasShraibman

#print axioms ParnasShraibman.isolation_le_boolean_rank
#print axioms ParnasShraibman.isolation_le_binary_rank
#print axioms ParnasShraibman.tournamentMatrix_rank
#print axioms ParnasShraibman.tournamentMatrix_diag_isolation
#print axioms ParnasShraibman.not_equiv_C2k_of_ge_four
#print axioms ParnasShraibman.borderingMatrix_rank
#print axioms ParnasShraibman.borderingMatrix_isolation
#print axioms ParnasShraibman.borderingMatrix_not_equiv_tournament
