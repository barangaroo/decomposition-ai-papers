/-
Clean-room Lean 4 machine-checked proofs of the three new infinite isolation families
beating 2d - 2 for all real ranks d >= 7 (zero sorries, standard axioms only, zero DFT/complex):

1. Theorem C (Iterated Twisted-Cyclic Operator T^s(C_{2p}), ALL s : ℕ, ALL p >= 1):
   - Iterated matrix on `IterIdx s p` (size 3^s * 2p x 3^s * 2p) is {0, 1},
   - Main diagonal is an explicit isolation set of size 3^s * 2p (hence R_bin = R_bool = i = 3^s * 2p),
   - Exact real rank = 3^s + 2^s * p (proved via pure-real 3x3 block elimination on +-1 eigenspaces!).

2. Theorem A (Bordered Twisted-Cyclic Family M^+_{3, 2p}, ALL p >= 1; odd d = 2p + 3 >= 7 for p >= 2):
   - Matrix of size (6p + 1) x (6p + 1) is {0, 1},
   - Main diagonal is an explicit isolation set of size 6p + 1 = 3d - 8,
   - Exact real rank = 2p + 3 = d (Schur complement 1 - a_+^T M_1 b_+ = 0 kills border row/col).

3. Theorem B (Doubly-Bordered Family M^{++}_{3, 2p}, ALL p >= 3; even d = 2p + 4 >= 10):
   - Matrix of size (6p + 3) x (6p + 3) is {0, 1},
   - Main diagonal is an explicit isolation set of size 6p + 3 = 3d - 9,
   - Exact real rank = 2p + 4 = d (unit block elimination using Schur scalar a^T M^+ b = -1).
-/

import TournamentAndBordering

open Matrix Finset BigOperators ParnasShraibman

namespace ParnasShraibman.HigherD

/-! ## 1. Pure-Real 3x3 Block-Elimination Rank Lemmas -/

/-- Matrix A ⊗ K_+ on Fin 3 × α where K_+ = [[1, 1, 0], [0, 1, 1], [1, 0, 1]]. -/
def kPlusMat {α : Type*} (A : Matrix α α ℝ) : Matrix (Fin 3 × α) (Fin 3 × α) ℝ :=
  Matrix.of fun ⟨r, i⟩ ⟨c, j⟩ ↦
    if (r.val = 0 ∧ c.val = 0) ∨ (r.val = 0 ∧ c.val = 1) ∨
       (r.val = 1 ∧ c.val = 1) ∨ (r.val = 1 ∧ c.val = 2) ∨
       (r.val = 2 ∧ c.val = 0) ∨ (r.val = 2 ∧ c.val = 2)
    then A i j else 0

/-- Matrix B ⊗ K_- on Fin 3 × β where K_- = [[1, -1, 0], [0, 1, 1], [1, 0, 1]]. -/
def kMinusMat {β : Type*} (B : Matrix β β ℝ) : Matrix (Fin 3 × β) (Fin 3 × β) ℝ :=
  Matrix.of fun ⟨r, i⟩ ⟨c, j⟩ ↦
    if r.val = 0 ∧ c.val = 1 then -B i j
    else if (r.val = 0 ∧ c.val = 0) ∨
            (r.val = 1 ∧ c.val = 1) ∨ (r.val = 1 ∧ c.val = 2) ∨
            (r.val = 2 ∧ c.val = 0) ∨ (r.val = 2 ∧ c.val = 2)
    then B i j else 0

/-- Equivalence Fin 3 × α ≃ α ⊕ (α ⊕ α). -/
def fin3ProdEquiv (α : Type*) : Fin 3 × α ≃ α ⊕ (α ⊕ α) where
  toFun
    | (⟨0, _⟩, a) => Sum.inl a
    | (⟨1, _⟩, a) => Sum.inr (Sum.inl a)
    | (⟨2, _⟩, a) => Sum.inr (Sum.inr a)
  invFun
    | Sum.inl a => (0, a)
    | Sum.inr (Sum.inl a) => (1, a)
    | Sum.inr (Sum.inr a) => (2, a)
  left_inv := fun ⟨r, a⟩ ↦ by fin_cases r <;> rfl
  right_inv := fun x ↦ by rcases x with a | (a | a) <;> rfl

/-- Helper: lift a 3x3 real scalar matrix K to K ⊗ I_α on Fin 3 × α. -/
def kronId {α : Type*} [DecidableEq α] (K : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3 × α) (Fin 3 × α) ℝ :=
  Matrix.of fun ⟨r, i⟩ ⟨c, j⟩ ↦ if i = j then K r c else 0

lemma kronId_mul {α : Type*} [Fintype α] [DecidableEq α]
    (K₁ K₂ : Matrix (Fin 3) (Fin 3) ℝ) :
    kronId (α := α) K₁ * kronId (α := α) K₂ = kronId (α := α) (K₁ * K₂) := by
  ext ⟨r, i⟩ ⟨c, j⟩
  simp only [kronId, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ]
  · simp only [hij, ↓reduceIte]
    apply Finset.sum_eq_zero; intro k _
    apply Finset.sum_eq_zero; intro x _
    by_cases hix : i = x
    · subst hix; simp [hij]
    · simp [hix]

lemma kronId_one {α : Type*} [DecidableEq α] :
    kronId (α := α) (1 : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
  ext ⟨r, i⟩ ⟨c, j⟩
  simp only [kronId, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hij : i = j <;> by_cases hrc : r = c <;> simp [hij, hrc]

lemma reindex_mul_reindex {m n k m' n' k' : Type*} [Fintype n] [Fintype n']
    (e₁ : m ≃ m') (e₂ : n ≃ n') (e₃ : k ≃ k') (A : Matrix m n ℝ) (B : Matrix n k ℝ) :
    A.reindex e₁ e₂ * B.reindex e₂ e₃ = (A * B).reindex e₁ e₃ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e₂.symm _ _ (fun _ ↦ rfl)

lemma rank_blockDiag3 {α : Type*} [Fintype α] [DecidableEq α]
    (A₀ A₁ A₂ : Matrix α α ℝ) :
    (Matrix.of fun (p q : Fin 3 × α) ↦
      if p.1 = q.1 then
        match p.1.val with
        | 0 => A₀ p.2 q.2
        | 1 => A₁ p.2 q.2
        | _ => A₂ p.2 q.2
      else 0).rank = A₀.rank + A₁.rank + A₂.rank := by
  let M : Matrix (Fin 3 × α) (Fin 3 × α) ℝ :=
    Matrix.of fun p q ↦
      if p.1 = q.1 then
        match p.1.val with
        | 0 => A₀ p.2 q.2
        | 1 => A₁ p.2 q.2
        | _ => A₂ p.2 q.2
      else 0
  have hre : M.reindex (fin3ProdEquiv α) (fin3ProdEquiv α) =
      Matrix.fromBlocks A₀ 0 0 (Matrix.fromBlocks A₁ 0 0 A₂) := by
    ext x y
    rcases x with i | (i | i) <;> rcases y with j | (j | j) <;>
      simp [M, fin3ProdEquiv]
  rw [← Matrix.rank_reindex (fin3ProdEquiv α) (fin3ProdEquiv α) M, hre,
      rank_fromBlocks_zero, rank_fromBlocks_zero, add_assoc]

lemma reindex_one {m m' : Type*} [DecidableEq m] [DecidableEq m'] (e : m ≃ m') :
    (1 : Matrix m m ℝ).reindex e e = 1 := by
  ext i j
  simp [Matrix.one_apply]

lemma rank_kPlusMat {α : Type*} [Fintype α] [DecidableEq α] (A : Matrix α α ℝ) :
    (kPlusMat A).rank = 3 * A.rank := by
  let E : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0; -1, 1, 1]
  let Einv : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0; 1, -1, 1]
  let F : Matrix (Fin 3) (Fin 3) ℝ := !![1, -1, 1; 0, 1, -1; 0, 0, 1]
  let Finv : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 0; 0, 1, 1; 0, 0, 1]
  have hE : IsUnit (kronId (α := α) E) := by
    refine ⟨⟨kronId E, kronId Einv, ?_, ?_⟩, rfl⟩
    · rw [kronId_mul, show E * Einv = 1 by ext r c; fin_cases r <;> fin_cases c <;> simp [E, Einv, Matrix.mul_apply, Fin.sum_univ_three], kronId_one]
    · rw [kronId_mul, show Einv * E = 1 by ext r c; fin_cases r <;> fin_cases c <;> simp [E, Einv, Matrix.mul_apply, Fin.sum_univ_three], kronId_one]
  have hF : IsUnit (kronId (α := α) F) := by
    refine ⟨⟨kronId F, kronId Finv, ?_, ?_⟩, rfl⟩
    · rw [kronId_mul, show F * Finv = 1 by ext r c; fin_cases r <;> fin_cases c <;> simp [F, Finv, Matrix.mul_apply, Fin.sum_univ_three], kronId_one]
    · rw [kronId_mul, show Finv * F = 1 by ext r c; fin_cases r <;> fin_cases c <;> simp [F, Finv, Matrix.mul_apply, Fin.sum_univ_three], kronId_one]
  have hdiag :
      kronId (α := α) E * kPlusMat A * kronId (α := α) F =
      Matrix.of fun (p q : Fin 3 × α) ↦
        if p.1 = q.1 then
          match p.1.val with
          | 0 => A p.2 q.2
          | 1 => A p.2 q.2
          | _ => ((2 : ℝ) • A) p.2 q.2
        else 0 := by
    ext ⟨r, i⟩ ⟨c, j⟩
    simp only [kronId, kPlusMat, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type,
      Fin.sum_univ_three]
    fin_cases r <;> fin_cases c <;>
      (simp [E, F]; try ring)
  have h2nz : (2 : ℝ) ∈ nonZeroDivisors ℝ := by
    rw [mem_nonZeroDivisors_iff_ne_zero]; norm_num
  calc (kPlusMat A).rank
      = (kronId (α := α) E * kPlusMat A * kronId (α := α) F).rank := by
        rw [rank_mul_eq_left_of_isUnit _ hF, rank_mul_eq_right_of_isUnit hE]
    _ = A.rank + A.rank + ((2 : ℝ) • A).rank := by
        rw [hdiag]; exact rank_blockDiag3 A A ((2 : ℝ) • A)
    _ = 3 * A.rank := by
        rw [Matrix.rank_smul_of_mem_nonZeroDivisors A h2nz]; omega

lemma rank_kMinusMat {β : Type*} [Fintype β] [DecidableEq β] (B : Matrix β β ℝ) :
    (kMinusMat B).rank = 2 * B.rank := by
  let E : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0; -1, -1, 1]
  let Einv : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0; 1, 1, 1]
  let F : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, -1; 0, 1, -1; 0, 0, 1]
  let Finv : Matrix (Fin 3) (Fin 3) ℝ := !![1, -1, 0; 0, 1, 1; 0, 0, 1]
  have hE : IsUnit (kronId (α := β) E) := by
    refine ⟨⟨kronId E, kronId Einv, ?_, ?_⟩, rfl⟩
    · rw [kronId_mul, show E * Einv = 1 by ext r c; fin_cases r <;> fin_cases c <;> simp [E, Einv, Matrix.mul_apply, Fin.sum_univ_three], kronId_one]
    · rw [kronId_mul, show Einv * E = 1 by ext r c; fin_cases r <;> fin_cases c <;> simp [E, Einv, Matrix.mul_apply, Fin.sum_univ_three], kronId_one]
  have hF : IsUnit (kronId (α := β) F) := by
    refine ⟨⟨kronId F, kronId Finv, ?_, ?_⟩, rfl⟩
    · rw [kronId_mul, show F * Finv = 1 by ext r c; fin_cases r <;> fin_cases c <;> simp [F, Finv, Matrix.mul_apply, Fin.sum_univ_three], kronId_one]
    · rw [kronId_mul, show Finv * F = 1 by ext r c; fin_cases r <;> fin_cases c <;> simp [F, Finv, Matrix.mul_apply, Fin.sum_univ_three], kronId_one]
  have hdiag :
      kronId (α := β) E * kMinusMat B * kronId (α := β) F =
      Matrix.of fun (p q : Fin 3 × β) ↦
        if p.1 = q.1 then
          match p.1.val with
          | 0 => B p.2 q.2
          | 1 => B p.2 q.2
          | _ => (0 : Matrix β β ℝ) p.2 q.2
        else 0 := by
    ext ⟨r, i⟩ ⟨c, j⟩
    simp only [kronId, kMinusMat, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type,
      Fin.sum_univ_three]
    fin_cases r <;> fin_cases c <;>
      simp [E, F]
  calc (kMinusMat B).rank
      = (kronId (α := β) E * kMinusMat B * kronId (α := β) F).rank := by
        rw [rank_mul_eq_left_of_isUnit _ hF, rank_mul_eq_right_of_isUnit hE]
    _ = B.rank + B.rank + (0 : Matrix β β ℝ).rank := by
        rw [hdiag]; exact rank_blockDiag3 B B (0 : Matrix β β ℝ)
    _ = 2 * B.rank := by
        rw [Matrix.rank_zero]; omega

/-! ## 2. Theorem C — Iterated Twisted-Cyclic Operator T^s(C_{2p}) -/

/-- Permutation matrix of a bijection τ : α ≃ α: (permMat τ) i j = 1 iff τ i = j. -/
def permMat {α : Type*} [DecidableEq α] (τ : α ≃ α) : Matrix α α ℝ :=
  Matrix.of fun i j ↦ if τ i = j then 1 else 0

/-- The 3n x 3n twisted-cyclic operator T(M, τ) = [[M, τM, 0], [0, M, M], [M, 0, M]]. -/
def twistedOp {α : Type*} (M : Matrix α α ℝ) (τ : α ≃ α) :
    Matrix (Fin 3 × α) (Fin 3 × α) ℝ :=
  Matrix.of fun ⟨r, i⟩ ⟨c, j⟩ ↦
    if r.val = 0 ∧ c.val = 1 then M (τ i) j
    else if (r.val = 0 ∧ c.val = 0) ∨
            (r.val = 1 ∧ c.val = 1) ∨ (r.val = 1 ∧ c.val = 2) ∨
            (r.val = 2 ∧ c.val = 0) ∨ (r.val = 2 ∧ c.val = 2)
    then M i j else 0

theorem twistedOp_zero_one {α : Type*} {M : Matrix α α ℝ} (hM : IsZeroOne M) (τ : α ≃ α) :
    IsZeroOne (twistedOp M τ) := by
  rintro ⟨r, i⟩ ⟨c, j⟩
  simp only [twistedOp, Matrix.of_apply]
  split_ifs
  · exact hM (τ i) j
  · exact hM i j
  · left; rfl

theorem twistedOp_diag_isolation {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hIso : IsIsolationSet M (diagSet α)) (τ : α ≃ α) :
    IsIsolationSet (twistedOp M τ) (diagSet (Fin 3 × α)) := by
  constructor
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨⟨r, i⟩, _, rfl⟩
    have hi : M i i = 1 := hIso.1 (i, i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    fin_cases r <;> simp [twistedOp, hi]
  · intro p hp q hq hpq
    rcases Finset.mem_image.mp hp with ⟨⟨r₁, i₁⟩, _, rfl⟩
    rcases Finset.mem_image.mp hq with ⟨⟨r₂, i₂⟩, _, rfl⟩
    have hne : (r₁, i₁) ≠ (r₂, i₂) := fun h ↦ hpq (by rw [h])
    refine ⟨hne, hne, ?_⟩
    rintro ⟨h1, h2⟩
    by_cases hr : r₁ = r₂
    · subst hr
      have hi : i₁ ≠ i₂ := fun h ↦ hne (by rw [h])
      have hno := (hIso.2 (i₁, i₁) (Finset.mem_image.mpr ⟨i₁, Finset.mem_univ _, rfl⟩)
        (i₂, i₂) (Finset.mem_image.mpr ⟨i₂, Finset.mem_univ _, rfl⟩)
        (fun h ↦ hi (Prod.mk.inj h).1)).2.2
      fin_cases r₁ <;> simp [twistedOp] at h1 h2 <;> exact hno ⟨h1, h2⟩
    · fin_cases r₁ <;> fin_cases r₂ <;> simp [twistedOp] at hr h1 h2

/-- Simultaneous block-diagonalization of (M, τ) into (+1)-block A and (-1)-block B. -/
structure SplitDiag {α : Type} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) (τ : α ≃ α) (rPos rNeg : ℕ) where
  αPos : Type
  αNeg : Type
  [finPos : Fintype αPos]
  [decPos : DecidableEq αPos]
  [finNeg : Fintype αNeg]
  [decNeg : DecidableEq αNeg]
  e : α ≃ αPos ⊕ αNeg
  A : Matrix αPos αPos ℝ
  B : Matrix αNeg αNeg ℝ
  P : Matrix (αPos ⊕ αNeg) (αPos ⊕ αNeg) ℝ
  hP : IsUnit P
  hA : A.rank = rPos
  hB : B.rank = rNeg
  hM : P * M.reindex e e = Matrix.fromBlocks A 0 0 B * P
  hT : P * (permMat τ).reindex e e = Matrix.fromBlocks 1 0 0 (-1) * P

attribute [instance] SplitDiag.finPos SplitDiag.decPos SplitDiag.finNeg SplitDiag.decNeg

lemma SplitDiag.rank_eq {α : Type} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} {τ : α ≃ α} {rPos rNeg : ℕ}
    (sd : SplitDiag M τ rPos rNeg) : M.rank = rPos + rNeg := by
  have h1 : (sd.P * M.reindex sd.e sd.e).rank = M.rank := by
    rw [rank_mul_eq_right_of_isUnit sd.hP, Matrix.rank_reindex]
  have h2 : (Matrix.fromBlocks sd.A 0 0 sd.B * sd.P).rank = rPos + rNeg := by
    rw [rank_mul_eq_left_of_isUnit _ sd.hP, rank_fromBlocks_zero, sd.hA, sd.hB]
  rw [← h1, sd.hM, h2]

/-- Equivalence (Fin 3 × (αPos ⊕ αNeg)) ≃ (Fin 3 × αPos) ⊕ (Fin 3 × αNeg). -/
def prodSumEquiv (αPos αNeg : Type) :
    Fin 3 × (αPos ⊕ αNeg) ≃ (Fin 3 × αPos) ⊕ (Fin 3 × αNeg) where
  toFun
    | (r, Sum.inl a) => Sum.inl (r, a)
    | (r, Sum.inr b) => Sum.inr (r, b)
  invFun
    | Sum.inl (r, a) => (r, Sum.inl a)
    | Sum.inr (r, b) => (r, Sum.inr b)
  left_inv := fun ⟨r, x⟩ ↦ by cases x <;> rfl
  right_inv := fun x ↦ by rcases x with ⟨r, a⟩ | ⟨r, b⟩ <;> rfl

/-- Helper: reindex 3 copies of P from (Fin 3 × (αPos ⊕ αNeg)) onto ((Fin 3 × αPos) ⊕ (Fin 3 × αNeg)). -/
def liftBlockP {αPos αNeg : Type} [DecidableEq αPos] [DecidableEq αNeg]
    (P : Matrix (αPos ⊕ αNeg) (αPos ⊕ αNeg) ℝ) :
    Matrix ((Fin 3 × αPos) ⊕ (Fin 3 × αNeg)) ((Fin 3 × αPos) ⊕ (Fin 3 × αNeg)) ℝ :=
  (Matrix.of fun (p q : Fin 3 × (αPos ⊕ αNeg)) ↦ if p.1 = q.1 then P p.2 q.2 else 0).reindex
    (prodSumEquiv αPos αNeg) (prodSumEquiv αPos αNeg)

/-- Induction step for Theorem C: SplitDiag (M, τ) (rPos, rNeg) lifts to
SplitDiag (twistedOp M τ, id × τ) (3 * rPos, 2 * rNeg)! -/
def SplitDiag.step {α : Type} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} {τ : α ≃ α} {rPos rNeg : ℕ}
    (sd : SplitDiag M τ rPos rNeg) :
    SplitDiag (twistedOp M τ) (Equiv.prodCongr (Equiv.refl (Fin 3)) τ) (3 * rPos) (2 * rNeg) := by
  let e' : Fin 3 × α ≃ (Fin 3 × sd.αPos) ⊕ (Fin 3 × sd.αNeg) :=
    (Equiv.prodCongr (Equiv.refl (Fin 3)) sd.e).trans (prodSumEquiv sd.αPos sd.αNeg)
  let P3_raw : Matrix (Fin 3 × (sd.αPos ⊕ sd.αNeg)) (Fin 3 × (sd.αPos ⊕ sd.αNeg)) ℝ :=
    Matrix.of fun p q ↦ if p.1 = q.1 then sd.P p.2 q.2 else 0
  let P' := P3_raw.reindex (prodSumEquiv sd.αPos sd.αNeg) (prodSumEquiv sd.αPos sd.αNeg)
  have hP' : IsUnit P' := by
    rcases sd.hP with ⟨⟨u, uinv, huv, hvu⟩, rfl⟩
    let Q3_raw : Matrix (Fin 3 × (sd.αPos ⊕ sd.αNeg)) (Fin 3 × (sd.αPos ⊕ sd.αNeg)) ℝ :=
      Matrix.of fun p q ↦ if p.1 = q.1 then uinv p.2 q.2 else 0
    let Q' := Q3_raw.reindex (prodSumEquiv sd.αPos sd.αNeg) (prodSumEquiv sd.αPos sd.αNeg)
    refine ⟨⟨P', Q', ?_, ?_⟩, rfl⟩
    · rw [reindex_mul_reindex]
      have hmul : P3_raw * Q3_raw = 1 := by
        ext ⟨r₁, x⟩ ⟨r₂, y⟩
        simp only [P3_raw, Q3_raw, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply,
          Prod.mk.injEq, Fintype.sum_prod_type]
        by_cases hr : r₁ = r₂
        · subst hr
          simp only [↓reduceIte, true_and, mul_ite, mul_zero, ite_mul, zero_mul,
            Finset.sum_ite_eq, Finset.mem_univ]
          have := congr_fun (congr_fun huv x) y
          simpa [Matrix.mul_apply, Matrix.one_apply] using this
        · simp only [hr, false_and, ↓reduceIte]
          apply Finset.sum_eq_zero; intro r _
          apply Finset.sum_eq_zero; intro z _
          by_cases h1 : r₁ = r
          · subst h1; simp [hr]
          · simp [h1]
      rw [hmul, reindex_one]
    · rw [reindex_mul_reindex]
      have hmul : Q3_raw * P3_raw = 1 := by
        ext ⟨r₁, x⟩ ⟨r₂, y⟩
        simp only [P3_raw, Q3_raw, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply,
          Prod.mk.injEq, Fintype.sum_prod_type]
        by_cases hr : r₁ = r₂
        · subst hr
          simp only [↓reduceIte, true_and, mul_ite, mul_zero, ite_mul, zero_mul,
            Finset.sum_ite_eq, Finset.mem_univ]
          have := congr_fun (congr_fun hvu x) y
          simpa [Matrix.mul_apply, Matrix.one_apply] using this
        · simp only [hr, false_and, ↓reduceIte]
          apply Finset.sum_eq_zero; intro r _
          apply Finset.sum_eq_zero; intro z _
          by_cases h1 : r₁ = r
          · subst h1; simp [hr]
          · simp [h1]
      rw [hmul, reindex_one]
  -- Key helper identities from sd.hM and sd.hT!
  have hPM_apply : ∀ (x y : sd.αPos ⊕ sd.αNeg),
      (∑ z : sd.αPos ⊕ sd.αNeg, sd.P x z * M (sd.e.symm z) (sd.e.symm y)) =
      (Matrix.fromBlocks sd.A 0 0 sd.B * sd.P) x y := fun x y ↦ by
    have := congr_fun (congr_fun sd.hM x) y
    simpa [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply] using this
  have hPTM_apply : ∀ (x y : sd.αPos ⊕ sd.αNeg),
      (∑ z : sd.αPos ⊕ sd.αNeg, sd.P x z * M (τ (sd.e.symm z)) (sd.e.symm y)) =
      (Matrix.fromBlocks sd.A 0 0 (-sd.B) * sd.P) x y := by
    -- Notice (permMat τ) * M has entry (i, j) = M (τ i) j!
    have hTM : (permMat τ).reindex sd.e sd.e * M.reindex sd.e sd.e =
        (Matrix.of fun i j ↦ M (τ i) j).reindex sd.e sd.e := by
      rw [reindex_mul_reindex]
      congr 1
      ext i j
      simp [permMat, Matrix.mul_apply]
    have hmul : sd.P * ((permMat τ).reindex sd.e sd.e * M.reindex sd.e sd.e) =
        Matrix.fromBlocks sd.A 0 0 (-sd.B) * sd.P := by
      rw [← Matrix.mul_assoc, sd.hT, Matrix.mul_assoc, sd.hM, ← Matrix.mul_assoc,
        Matrix.fromBlocks_multiply]
      simp
    intro x y
    rw [hTM] at hmul
    have := congr_fun (congr_fun hmul x) y
    simpa [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply] using this
  have hPT_apply : ∀ (x y : sd.αPos ⊕ sd.αNeg),
      (∑ z : sd.αPos ⊕ sd.αNeg, sd.P x z * (if τ (sd.e.symm z) = sd.e.symm y then 1 else 0)) =
      (Matrix.fromBlocks (1 : Matrix sd.αPos sd.αPos ℝ) 0 0 (-1 : Matrix sd.αNeg sd.αNeg ℝ) * sd.P) x y := fun x y ↦ by
    have := congr_fun (congr_fun sd.hT x) y
    simpa [permMat, Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply] using this
  refine
    { αPos := Fin 3 × sd.αPos
      αNeg := Fin 3 × sd.αNeg
      e := e'
      A := kPlusMat sd.A
      B := kMinusMat sd.B
      P := P'
      hP := hP'
      hA := by rw [rank_kPlusMat, sd.hA]
      hB := by rw [rank_kMinusMat, sd.hB]
      hM := ?_
      hT := ?_ }
  · -- Verify P' * (twistedOp M τ).reindex e' e' = fromBlocks (kPlusMat A) 0 0 (kMinusMat B) * P'
    ext x y
    have hLHS :
        (P' * (twistedOp M τ).reindex e' e') x y =
        ∑ z : sd.αPos ⊕ sd.αNeg,
          sd.P ((prodSumEquiv _ _).symm x).2 z *
          twistedOp M τ (((prodSumEquiv _ _).symm x).1, sd.e.symm z)
            (((prodSumEquiv _ _).symm y).1, sd.e.symm ((prodSumEquiv _ _).symm y).2) := by
      simp only [P', P3_raw, e', Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.of_apply]
      rw [← Fintype.sum_equiv (prodSumEquiv sd.αPos sd.αNeg) _ _ (fun _ ↦ by rfl)]
      simp only [Equiv.symm_apply_apply, Equiv.symm_trans_apply, Equiv.prodCongr_symm,
        Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply, Prod.map_apply, id_eq]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single ((prodSumEquiv _ _).symm x).1]
      · simp only [↓reduceIte, Prod.map, Equiv.refl_apply]
      · intro r' _ hr'; simp [Ne.symm hr']
      · intro hx; exact absurd (Finset.mem_univ _) hx
    rw [hLHS]
    rcases x with ⟨r, a⟩ | ⟨r, b⟩ <;> rcases y with ⟨c, a'⟩ | ⟨c, b'⟩
    · simp only [prodSumEquiv, Equiv.coe_fn_symm_mk]
      have hR : (Matrix.fromBlocks (kPlusMat sd.A) 0 0 (kMinusMat sd.B) * P')
          (Sum.inl (r, a)) (Sum.inl (c, a')) =
          ∑ k : sd.αPos, kPlusMat sd.A (r, a) (c, k) * sd.P (Sum.inl k) (Sum.inl a') := by
        simp only [P', P3_raw, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
          Matrix.reindex_apply, Matrix.submatrix_apply, prodSumEquiv, Equiv.coe_fn_symm_mk,
          Matrix.of_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single c]
        · simp
        · intro r' _ hr'; simp [hr']
        · intro hc; exact absurd (Finset.mem_univ c) hc
      rw [hR]
      fin_cases r <;> fin_cases c
      all_goals
        simp [twistedOp, kPlusMat]
      · simpa [Matrix.mul_apply, Fintype.sum_sum_type] using hPM_apply (Sum.inl a) (Sum.inl a')
      · simpa [Matrix.mul_apply, Fintype.sum_sum_type] using hPTM_apply (Sum.inl a) (Sum.inl a')
      · simpa [Matrix.mul_apply, Fintype.sum_sum_type] using hPM_apply (Sum.inl a) (Sum.inl a')
      · simpa [Matrix.mul_apply, Fintype.sum_sum_type] using hPM_apply (Sum.inl a) (Sum.inl a')
      · simpa [Matrix.mul_apply, Fintype.sum_sum_type] using hPM_apply (Sum.inl a) (Sum.inl a')
      · simpa [Matrix.mul_apply, Fintype.sum_sum_type] using hPM_apply (Sum.inl a) (Sum.inl a')
    · simp only [prodSumEquiv, Equiv.coe_fn_symm_mk]
      have hR : (Matrix.fromBlocks (kPlusMat sd.A) 0 0 (kMinusMat sd.B) * P')
          (Sum.inl (r, a)) (Sum.inr (c, b')) =
          ∑ k : sd.αPos, kPlusMat sd.A (r, a) (c, k) * sd.P (Sum.inl k) (Sum.inr b') := by
        simp only [P', P3_raw, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
          Matrix.reindex_apply, Matrix.submatrix_apply, prodSumEquiv, Equiv.coe_fn_symm_mk,
          Matrix.of_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single c]
        · simp
        · intro r' _ hr'; simp [hr']
        · intro hc; exact absurd (Finset.mem_univ c) hc
      rw [hR]
      fin_cases r <;> fin_cases c
      all_goals
        simp [twistedOp, kPlusMat]
      · simpa [Matrix.mul_apply, Fintype.sum_sum_type] using hPM_apply (Sum.inl a) (Sum.inr b')
      · simpa [Matrix.mul_apply, Fintype.sum_sum_type] using hPTM_apply (Sum.inl a) (Sum.inr b')
      · simpa [Matrix.mul_apply, Fintype.sum_sum_type] using hPM_apply (Sum.inl a) (Sum.inr b')
      · simpa [Matrix.mul_apply, Fintype.sum_sum_type] using hPM_apply (Sum.inl a) (Sum.inr b')
      · simpa [Matrix.mul_apply, Fintype.sum_sum_type] using hPM_apply (Sum.inl a) (Sum.inr b')
      · simpa [Matrix.mul_apply, Fintype.sum_sum_type] using hPM_apply (Sum.inl a) (Sum.inr b')
    · simp only [prodSumEquiv, Equiv.coe_fn_symm_mk]
      have hR : (Matrix.fromBlocks (kPlusMat sd.A) 0 0 (kMinusMat sd.B) * P')
          (Sum.inr (r, b)) (Sum.inl (c, a')) =
          ∑ k : sd.αNeg, kMinusMat sd.B (r, b) (c, k) * sd.P (Sum.inr k) (Sum.inl a') := by
        simp only [P', P3_raw, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add,
          Matrix.reindex_apply, Matrix.submatrix_apply, prodSumEquiv, Equiv.coe_fn_symm_mk,
          Matrix.of_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single c]
        · simp
        · intro r' _ hr'; simp [hr']
        · intro hc; exact absurd (Finset.mem_univ c) hc
      rw [hR]
      fin_cases r <;> fin_cases c
      all_goals
        simp [twistedOp, kMinusMat]
      · simpa [Matrix.mul_apply, Fintype.sum_sum_type] using hPM_apply (Sum.inr b) (Sum.inl a')
      · simpa [Matrix.mul_apply, Fintype.sum_sum_type] using hPTM_apply (Sum.inr b) (Sum.inl a')
      · simpa [Matrix.mul_apply, Fintype.sum_sum_type] using hPM_apply (Sum.inr b) (Sum.inl a')
      · simpa [Matrix.mul_apply, Fintype.sum_sum_type] using hPM_apply (Sum.inr b) (Sum.inl a')
      · simpa [Matrix.mul_apply, Fintype.sum_sum_type] using hPM_apply (Sum.inr b) (Sum.inl a')
      · simpa [Matrix.mul_apply, Fintype.sum_sum_type] using hPM_apply (Sum.inr b) (Sum.inl a')
    · simp only [prodSumEquiv, Equiv.coe_fn_symm_mk]
      have hR : (Matrix.fromBlocks (kPlusMat sd.A) 0 0 (kMinusMat sd.B) * P')
          (Sum.inr (r, b)) (Sum.inr (c, b')) =
          ∑ k : sd.αNeg, kMinusMat sd.B (r, b) (c, k) * sd.P (Sum.inr k) (Sum.inr b') := by
        simp only [P', P3_raw, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add,
          Matrix.reindex_apply, Matrix.submatrix_apply, prodSumEquiv, Equiv.coe_fn_symm_mk,
          Matrix.of_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single c]
        · simp
        · intro r' _ hr'; simp [hr']
        · intro hc; exact absurd (Finset.mem_univ c) hc
      rw [hR]
      fin_cases r <;> fin_cases c
      all_goals
        simp [twistedOp, kMinusMat]
      · simpa [Matrix.mul_apply, Fintype.sum_sum_type] using hPM_apply (Sum.inr b) (Sum.inr b')
      · simpa [Matrix.mul_apply, Fintype.sum_sum_type] using hPTM_apply (Sum.inr b) (Sum.inr b')
      · simpa [Matrix.mul_apply, Fintype.sum_sum_type] using hPM_apply (Sum.inr b) (Sum.inr b')
      · simpa [Matrix.mul_apply, Fintype.sum_sum_type] using hPM_apply (Sum.inr b) (Sum.inr b')
      · simpa [Matrix.mul_apply, Fintype.sum_sum_type] using hPM_apply (Sum.inr b) (Sum.inr b')
      · simpa [Matrix.mul_apply, Fintype.sum_sum_type] using hPM_apply (Sum.inr b) (Sum.inr b')
  · -- Verify P' * (permMat (id × τ)).reindex e' e' = fromBlocks 1 0 0 (-1) * P'
    ext x y
    have hLHS :
        (P' * (permMat (Equiv.prodCongr (Equiv.refl (Fin 3)) τ)).reindex e' e') x y =
        ∑ z : sd.αPos ⊕ sd.αNeg,
          sd.P ((prodSumEquiv _ _).symm x).2 z *
          (if ((prodSumEquiv _ _).symm x).1 = ((prodSumEquiv _ _).symm y).1 ∧
              τ (sd.e.symm z) = sd.e.symm ((prodSumEquiv _ _).symm y).2 then 1 else 0) := by
      simp only [P', P3_raw, e', permMat, Matrix.mul_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, Matrix.of_apply]
      rw [← Fintype.sum_equiv (prodSumEquiv sd.αPos sd.αNeg) _ _ (fun _ ↦ by rfl)]
      simp only [Equiv.symm_apply_apply, Equiv.symm_trans_apply, Equiv.prodCongr_symm,
        Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply, Prod.map_apply, id_eq,
        Prod.mk.injEq]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single ((prodSumEquiv _ _).symm x).1]
      · simp only [↓reduceIte, Prod.map, Equiv.refl_apply, Prod.mk.injEq]
      · intro r' _ hr'; simp [Ne.symm hr']
      · intro hx; exact absurd (Finset.mem_univ _) hx
    rw [hLHS]
    let D_pm : Matrix ((Fin 3 × sd.αPos) ⊕ (Fin 3 × sd.αNeg)) ((Fin 3 × sd.αPos) ⊕ (Fin 3 × sd.αNeg)) ℝ :=
      Matrix.fromBlocks (1 : Matrix (Fin 3 × sd.αPos) (Fin 3 × sd.αPos) ℝ) 0 0
        (-1 : Matrix (Fin 3 × sd.αNeg) (Fin 3 × sd.αNeg) ℝ)
    change _ = (D_pm * P') x y
    rcases x with ⟨r, a⟩ | ⟨r, b⟩ <;> rcases y with ⟨c, a'⟩ | ⟨c, b'⟩
    · simp only [prodSumEquiv, Equiv.coe_fn_symm_mk]
      have hR : (D_pm * P') (Sum.inl (r, a)) (Sum.inl (c, a')) =
          if r = c then sd.P (Sum.inl a) (Sum.inl a') else 0 := by
        simp only [D_pm, P', P3_raw, Matrix.mul_apply, Fintype.sum_sum_type,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul,
          Finset.sum_const_zero, add_zero, Matrix.reindex_apply, Matrix.submatrix_apply,
          prodSumEquiv, Equiv.coe_fn_symm_mk, Matrix.of_apply, Matrix.one_apply]
        rw [Finset.sum_eq_single (r, a)]
        · simp
        · intro x _ hx; simp [Ne.symm hx]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hR]
      by_cases hrc : r = c
      · subst hrc
        have h := hPT_apply (Sum.inl a) (Sum.inl a')
        simpa [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] using h
      · simp [hrc]
    · simp only [prodSumEquiv, Equiv.coe_fn_symm_mk]
      have hR : (D_pm * P') (Sum.inl (r, a)) (Sum.inr (c, b')) =
          if r = c then sd.P (Sum.inl a) (Sum.inr b') else 0 := by
        simp only [D_pm, P', P3_raw, Matrix.mul_apply, Fintype.sum_sum_type,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul,
          Finset.sum_const_zero, add_zero, Matrix.reindex_apply, Matrix.submatrix_apply,
          prodSumEquiv, Equiv.coe_fn_symm_mk, Matrix.of_apply, Matrix.one_apply]
        rw [Finset.sum_eq_single (r, a)]
        · simp
        · intro x _ hx; simp [Ne.symm hx]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hR]
      by_cases hrc : r = c
      · subst hrc
        have h := hPT_apply (Sum.inl a) (Sum.inr b')
        simpa [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] using h
      · simp [hrc]
    · simp only [prodSumEquiv, Equiv.coe_fn_symm_mk]
      have hR : (D_pm * P') (Sum.inr (r, b)) (Sum.inl (c, a')) =
          if r = c then -sd.P (Sum.inr b) (Sum.inl a') else 0 := by
        simp only [D_pm, P', P3_raw, Matrix.mul_apply, Fintype.sum_sum_type,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
          Finset.sum_const_zero, zero_add, Matrix.reindex_apply, Matrix.submatrix_apply,
          prodSumEquiv, Equiv.coe_fn_symm_mk, Matrix.of_apply, Matrix.neg_apply, Matrix.one_apply]
        rw [Finset.sum_eq_single (r, b)]
        · simp
        · intro x _ hx; simp [Ne.symm hx]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hR]
      by_cases hrc : r = c
      · subst hrc
        have h := hPT_apply (Sum.inr b) (Sum.inl a')
        simpa [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] using h
      · simp [hrc]
    · simp only [prodSumEquiv, Equiv.coe_fn_symm_mk]
      have hR : (D_pm * P') (Sum.inr (r, b)) (Sum.inr (c, b')) =
          if r = c then -sd.P (Sum.inr b) (Sum.inr b') else 0 := by
        simp only [D_pm, P', P3_raw, Matrix.mul_apply, Fintype.sum_sum_type,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
          Finset.sum_const_zero, zero_add, Matrix.reindex_apply, Matrix.submatrix_apply,
          prodSumEquiv, Equiv.coe_fn_symm_mk, Matrix.of_apply, Matrix.neg_apply, Matrix.one_apply]
        rw [Finset.sum_eq_single (r, b)]
        · simp
        · intro x _ hx; simp [Ne.symm hx]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hR]
      by_cases hrc : r = c
      · subst hrc
        have h := hPT_apply (Sum.inr b) (Sum.inr b')
        simpa [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] using h
      · simp [hrc]

/-- Antipodal cyclic shift S^p on Fin (2 * p): i ↦ (i + p) % (2 * p). -/
def shiftHalf (p : ℕ) : Fin (2 * p) ≃ Fin (2 * p) :=
  (sumEquivFin2k p).symm.trans ((Equiv.sumComm (Fin p) (Fin p)).trans (sumEquivFin2k p))

/-- Base case: C_{2p} with involution shiftHalf p has SplitDiag with (rPos, rNeg) = (1, p)! -/
def circulantSplitDiag (p : ℕ) (hp : 1 ≤ p) :
    SplitDiag (circulantC2k p) (shiftHalf p) 1 p := by
  let T := transTournament p
  have hT := isTournament_trans p
  let J : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun _ _ ↦ 1
  let S : Matrix (Fin p) (Fin p) ℝ := T - Tᵀ
  let P : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℝ := Matrix.fromBlocks 1 1 1 (-1)
  have hP2 : P * P = (2 : ℝ) • (1 : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℝ) := by
    simp only [P, Matrix.fromBlocks_multiply, mul_one, mul_neg, neg_neg, add_neg_cancel]
    ext x y
    cases x <;> cases y <;> simp [Matrix.one_apply] <;> split_ifs <;> norm_num
  have hP : IsUnit P := by
    refine ⟨⟨P, (1 / 2 : ℝ) • P, ?_, ?_⟩, rfl⟩
    · rw [Matrix.mul_smul, hP2, smul_smul]; norm_num
    · rw [Matrix.smul_mul, hP2, smul_smul]; norm_num
  have hre_C : (circulantC2k p).reindex (sumEquivFin2k p).symm (sumEquivFin2k p).symm =
      tournamentMatrix T := by
    ext x y
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
    exact (tournamentMatrix_trans_eq_C2k p x y).symm
  have hre_T : (permMat (shiftHalf p)).reindex (sumEquivFin2k p).symm (sumEquivFin2k p).symm =
      Matrix.fromBlocks (0 : Matrix (Fin p) (Fin p) ℝ) 1 1 0 := by
    ext x y
    simp only [permMat, shiftHalf, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
      Equiv.symm_symm, Equiv.trans_apply, Equiv.symm_apply_apply]
    cases x <;> cases y <;> simp [Matrix.one_apply, eq_comm]
  have hsum : (1 : Matrix (Fin p) (Fin p) ℝ) + T + Tᵀ = J := by
    ext i j
    simp only [J, Matrix.add_apply, Matrix.one_apply, Matrix.transpose_apply, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; simp [T, hT.2.1 i]
    · simp only [hij, ↓reduceIte, zero_add]; exact hT.2.2 i j hij
  refine
    { αPos := Fin p
      αNeg := Fin p
      e := (sumEquivFin2k p).symm
      A := J
      B := 1 + S
      P := P
      hP := hP
      hA := rank_allOnes hp
      hB := rank_one_add_skew S (by simp [S])
      hM := ?_
      hT := ?_ }
  · rw [hre_C]
    simp only [P, tournamentMatrix, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
      Matrix.zero_mul, Matrix.mul_zero, Matrix.neg_mul, Matrix.mul_neg, add_zero, zero_add,
      neg_zero, neg_neg]
    congr 1
    · rw [add_comm]; exact hsum
    · ext i j; simp [S]; ring
    · ext i j; simp [S]; ring
  · rw [hre_T]
    simp only [P, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
      Matrix.mul_zero, add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg, neg_zero, neg_neg]

/-- Recursive index type for T^s(C_{2p}): size = 3^s * (2 * p). -/
@[reducible] def IterIdx (p : ℕ) : ℕ → Type
  | 0 => Fin (2 * p)
  | s + 1 => Fin 3 × IterIdx p s

@[reducible] instance instFintypeIterIdx (p : ℕ) : ∀ s, Fintype (IterIdx p s)
  | 0 => Fin.fintype (2 * p)
  | s + 1 => @instFintypeProd (Fin 3) (IterIdx p s) _ (instFintypeIterIdx p s)

@[reducible] instance instDecidableEqIterIdx (p : ℕ) : ∀ s, DecidableEq (IterIdx p s)
  | 0 => instDecidableEqFin (2 * p)
  | s + 1 => @instDecidableEqProd (Fin 3) (IterIdx p s) _ (instDecidableEqIterIdx p s)

lemma card_iterIdx (p : ℕ) : ∀ s, Fintype.card (IterIdx p s) = 3 ^ s * (2 * p)
  | 0 => by simp [IterIdx, Fintype.card_fin]
  | s + 1 => by
    change Fintype.card (Fin 3 × IterIdx p s) = 3 ^ (s + 1) * (2 * p)
    rw [Fintype.card_prod, Fintype.card_fin, card_iterIdx p s]
    ring

/-- Recursive involution and matrix for T^s(C_{2p}). -/
def iterTau (p : ℕ) : ∀ s, IterIdx p s ≃ IterIdx p s
  | 0 => shiftHalf p
  | s + 1 => Equiv.prodCongr (Equiv.refl (Fin 3)) (iterTau p s)

def iterMat (p : ℕ) : ∀ s, Matrix (IterIdx p s) (IterIdx p s) ℝ
  | 0 => circulantC2k p
  | s + 1 => twistedOp (iterMat p s) (iterTau p s)

def iterSplitDiag (p : ℕ) (hp : 1 ≤ p) :
    ∀ s, SplitDiag (iterMat p s) (iterTau p s) (3 ^ s) (2 ^ s * p)
  | 0 => by
    have h := circulantSplitDiag p hp
    simpa [iterMat, iterTau] using h
  | s + 1 => by
    have h := (iterSplitDiag p hp s).step
    have hr1 : 3 * 3 ^ s = 3 ^ (s + 1) := by ring
    have hr2 : 2 * (2 ^ s * p) = 2 ^ (s + 1) * p := by ring
    rw [← hr1, ← hr2]
    exact h

/-- MAIN THEOREM C (Iterated Twisted-Cyclic Family T^s(C_{2p}) for ALL s >= 0, ALL p >= 1):
Exact real rank = 3^s + 2^s * p, entries in {0, 1}, and explicit diagonal isolation set of
size 3^s * (2p) (hence R_bin = R_bool = i = 3^s * 2p). -/
theorem iteratedTwisted_zero_one (p : ℕ) : ∀ s, IsZeroOne (iterMat p s)
  | 0 => fun i j ↦ by simp [iterMat, circulantC2k]; omega
  | s + 1 => twistedOp_zero_one (iteratedTwisted_zero_one p s) (iterTau p s)

theorem iteratedTwisted_diag_isolation (p : ℕ) (hp : 1 ≤ p) :
    ∀ s, IsIsolationSet (iterMat p s) (diagSet (IterIdx p s))
  | 0 => by
    have hC := tournamentMatrix_diag_isolation (isTournament_trans p)
    constructor
    · intro q hq
      rcases Finset.mem_image.mp hq with ⟨i, _, rfl⟩
      have hi := hC.1 ((sumEquivFin2k p).symm i, (sumEquivFin2k p).symm i)
        (Finset.mem_image.mpr ⟨(sumEquivFin2k p).symm i, Finset.mem_univ _, rfl⟩)
      simpa [iterMat, tournamentMatrix_trans_eq_C2k, Equiv.apply_symm_apply] using hi
    · intro q₁ hq₁ q₂ hq₂ hne
      rcases Finset.mem_image.mp hq₁ with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hq₂ with ⟨j, _, rfl⟩
      have hij : i ≠ j := fun h ↦ hne (by rw [h])
      refine ⟨hij, hij, ?_⟩
      rintro ⟨h1, h2⟩
      let xi := (sumEquivFin2k p).symm i
      let xj := (sumEquivFin2k p).symm j
      have hxne : xi ≠ xj := fun h ↦ hij ((sumEquivFin2k p).symm.injective h)
      have hno := (hC.2 (xi, xi) (Finset.mem_image.mpr ⟨xi, Finset.mem_univ _, rfl⟩)
        (xj, xj) (Finset.mem_image.mpr ⟨xj, Finset.mem_univ _, rfl⟩)
        (fun h ↦ hxne (Prod.mk.inj h).1)).2.2
      have h1' : tournamentMatrix (transTournament p) xi xj = 1 := by
        simpa [xi, xj, iterMat, tournamentMatrix_trans_eq_C2k, Equiv.apply_symm_apply] using h1
      have h2' : tournamentMatrix (transTournament p) xj xi = 1 := by
        simpa [xi, xj, iterMat, tournamentMatrix_trans_eq_C2k, Equiv.apply_symm_apply] using h2
      exact hno ⟨h1', h2'⟩
  | s + 1 => twistedOp_diag_isolation (iteratedTwisted_diag_isolation p hp s) (iterTau p s)

theorem iteratedTwisted_rank (p : ℕ) (hp : 1 ≤ p) (s : ℕ) :
    (iterMat p s).rank = 3 ^ s + 2 ^ s * p :=
  (iterSplitDiag p hp s).rank_eq

/-! ## 3. Theorem A — Bordered Twisted-Cyclic Family M^+_{3, 2p} (ALL p >= 1) -/

/-- The (6p + 1) x (6p + 1) matrix M^+_{3, 2p} on (Fin 3 × Fin (2p)) ⊕ Fin 1. -/
def mPlusMat (p : ℕ) : Matrix ((Fin 3 × Fin (2 * p)) ⊕ Fin 1) ((Fin 3 × Fin (2 * p)) ⊕ Fin 1) ℝ :=
  let M1 := twistedOp (circulantC2k p) (shiftHalf p)
  let c : Matrix (Fin 3 × Fin (2 * p)) (Fin 1) ℝ :=
    Matrix.of fun ⟨r, _⟩ _ ↦ if r.val = 2 then 1 else 0
  let r : Matrix (Fin 1) (Fin 3 × Fin (2 * p)) ℝ :=
    Matrix.of fun _ ⟨k, _⟩ ↦ if k.val = 0 then 1 else 0
  let d : Matrix (Fin 1) (Fin 1) ℝ := 1
  Matrix.fromBlocks M1 c r d

lemma circulantC2k_row_sum (p : ℕ) (i : Fin (2 * p)) :
    ∑ j : Fin (2 * p), circulantC2k p i j = (p : ℝ) := by
  have h := tournamentMatrix_row_sum (isTournament_trans p) ((sumEquivFin2k p).symm i)
  have heq :
      (∑ x : Fin p ⊕ Fin p, tournamentMatrix (transTournament p) ((sumEquivFin2k p).symm i) x) =
      ∑ j : Fin (2 * p), circulantC2k p i j := by
    refine Fintype.sum_equiv (sumEquivFin2k p) _ _ fun x ↦ ?_
    rw [tournamentMatrix_trans_eq_C2k, Equiv.apply_symm_apply]
  linarith

lemma circulantC2k_col_sum (p : ℕ) (j : Fin (2 * p)) :
    ∑ i : Fin (2 * p), circulantC2k p i j = (p : ℝ) := by
  have h := tournamentMatrix_col_sum (isTournament_trans p) ((sumEquivFin2k p).symm j)
  have heq :
      (∑ x : Fin p ⊕ Fin p, tournamentMatrix (transTournament p) x ((sumEquivFin2k p).symm j)) =
      ∑ i : Fin (2 * p), circulantC2k p i j := by
    refine Fintype.sum_equiv (sumEquivFin2k p) _ _ fun x ↦ ?_
    rw [tournamentMatrix_trans_eq_C2k, Equiv.apply_symm_apply]
  linarith

theorem mPlusMat_zero_one (p : ℕ) : IsZeroOne (mPlusMat p) := by
  have h1 : IsZeroOne (twistedOp (circulantC2k p) (shiftHalf p)) :=
    iteratedTwisted_zero_one p 1
  intro x y
  cases x with
  | inl i =>
    cases y with
    | inl j => exact h1 i j
    | inr _ => simp only [mPlusMat, Matrix.fromBlocks_apply₁₂, Matrix.of_apply]; split_ifs <;> simp
  | inr a =>
    cases y with
    | inl _ => simp only [mPlusMat, Matrix.fromBlocks_apply₂₁, Matrix.of_apply]; split_ifs <;> simp
    | inr b => right; simp [mPlusMat, Matrix.one_apply, Subsingleton.elim a b]

theorem mPlusMat_diag_isolation (p : ℕ) (hp : 1 ≤ p) :
    IsIsolationSet (mPlusMat p) (diagSet ((Fin 3 × Fin (2 * p)) ⊕ Fin 1)) := by
  have h1 := iteratedTwisted_diag_isolation p hp 1
  constructor
  · intro q hq
    rcases Finset.mem_image.mp hq with ⟨x, _, rfl⟩
    cases x with
    | inl i =>
      exact h1.1 (i, i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    | inr a =>
      simp [mPlusMat]
  · intro q₁ hq₁ q₂ hq₂ hne
    rcases Finset.mem_image.mp hq₁ with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hq₂ with ⟨y, _, rfl⟩
    have hxy : x ≠ y := fun h ↦ hne (by rw [h])
    refine ⟨hxy, hxy, ?_⟩
    rintro ⟨h_xy, h_yx⟩
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        have hij : i ≠ j := fun h ↦ hxy (by rw [h])
        exact (h1.2 (i, i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
          (j, j) (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
          (fun h ↦ hij (Prod.mk.inj h).1)).2.2 ⟨h_xy, h_yx⟩
      | inr a =>
        rcases i with ⟨r, ii⟩
        simp only [mPlusMat, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
          Matrix.of_apply] at h_xy h_yx
        fin_cases r <;> simp at h_xy h_yx
    | inr a =>
      cases y with
      | inl j =>
        rcases j with ⟨r, jj⟩
        simp only [mPlusMat, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
          Matrix.of_apply] at h_xy h_yx
        fin_cases r <;> simp at h_xy h_yx
      | inr b =>
        have : a = b := Subsingleton.elim a b
        exact hxy (by rw [this])

/-- MAIN THEOREM A: For EVERY p >= 1 (in particular odd d = 2p + 3 >= 7 for p >= 2),
M^+_{3, 2p} has size (6p + 1) x (6p + 1), exact real rank 2p + 3, and isolation set 6p + 1 = 3d - 8! -/
theorem mPlusMat_rank (p : ℕ) (hp : 1 ≤ p) : (mPlusMat p).rank = 2 * p + 3 := by
  let M1 := twistedOp (circulantC2k p) (shiftHalf p)
  let c : Matrix (Fin 3 × Fin (2 * p)) (Fin 1) ℝ :=
    Matrix.of fun ⟨r, _⟩ _ ↦ if r.val = 2 then 1 else 0
  let r : Matrix (Fin 1) (Fin 3 × Fin (2 * p)) ℝ :=
    Matrix.of fun _ ⟨k, _⟩ ↦ if k.val = 0 then 1 else 0
  let aPlus : Matrix (Fin 1) (Fin 3 × Fin (2 * p)) ℝ :=
    Matrix.of fun _ ⟨blk, _⟩ ↦
      if blk.val = 0 then 1 / (2 * (p : ℝ))
      else if blk.val = 1 then -(1 / (2 * (p : ℝ)))
      else 1 / (2 * (p : ℝ))
  let bPlus : Matrix (Fin 3 × Fin (2 * p)) (Fin 1) ℝ :=
    Matrix.of fun ⟨blk, _⟩ _ ↦
      if blk.val = 0 then 1 / (2 * (p : ℝ))
      else if blk.val = 1 then -(1 / (2 * (p : ℝ)))
      else 1 / (2 * (p : ℝ))
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hRowDep : aPlus * M1 = r := by
    ext _ ⟨k, j⟩
    simp only [aPlus, M1, r, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type,
      Fin.sum_univ_three]
    have hcs := circulantC2k_col_sum p j
    have hcs_shift : ∑ x : Fin (2 * p), circulantC2k p (shiftHalf p x) j = (p : ℝ) := by
      rw [← hcs]
      exact Fintype.sum_equiv (shiftHalf p) _ _ (fun _ ↦ rfl)
    fin_cases k
    · simp [twistedOp]
      simp_rw [← Finset.mul_sum]
      rw [hcs]
      field_simp [hp_ne]; ring
    · simp [twistedOp]
      simp_rw [← Finset.mul_sum]
      rw [hcs_shift, hcs]; ring
    · simp [twistedOp]
  have hColDep : M1 * bPlus = c := by
    ext ⟨blk, i⟩ _
    simp only [bPlus, M1, c, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type,
      Fin.sum_univ_three]
    have hrs := circulantC2k_row_sum p i
    have hrs_shift := circulantC2k_row_sum p (shiftHalf p i)
    fin_cases blk
    · simp [twistedOp]
      simp_rw [← Finset.sum_mul]
      rw [hrs, hrs_shift]; ring
    · simp [twistedOp]
    · simp [twistedOp]
      simp_rw [← Finset.sum_mul]
      rw [hrs]
      field_simp [hp_ne]; ring
  have hSchur : aPlus * c = 1 := by
    ext a b
    simp [aPlus, c, Matrix.mul_apply, Matrix.one_apply, Subsingleton.elim a b,
      Fintype.sum_prod_type, Fin.sum_univ_three]
    field_simp [hp_ne]
  let L : Matrix ((Fin 3 × Fin (2 * p)) ⊕ Fin 1) ((Fin 3 × Fin (2 * p)) ⊕ Fin 1) ℝ :=
    Matrix.fromBlocks 1 0 (-aPlus) 1
  let R : Matrix ((Fin 3 × Fin (2 * p)) ⊕ Fin 1) ((Fin 3 × Fin (2 * p)) ⊕ Fin 1) ℝ :=
    Matrix.fromBlocks 1 (-bPlus) 0 1
  have hL : IsUnit L := by
    refine ⟨⟨L, Matrix.fromBlocks 1 0 aPlus 1, ?_, ?_⟩, rfl⟩ <;>
    · rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
  have hR : IsUnit R := by
    refine ⟨⟨R, Matrix.fromBlocks 1 bPlus 0 1, ?_, ?_⟩, rfl⟩ <;>
    · rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
  have hblock : L * mPlusMat p * R = Matrix.fromBlocks M1 0 0 (0 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have hdef : mPlusMat p = Matrix.fromBlocks M1 c r 1 := rfl
    rw [hdef]
    simp only [L, R, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
      Matrix.mul_zero, add_zero, zero_add]
    congr 1
    · rw [Matrix.mul_neg, hColDep, neg_add_cancel]
    · rw [Matrix.neg_mul, hRowDep, neg_add_cancel]
    · rw [Matrix.neg_mul, hRowDep, neg_add_cancel, Matrix.zero_mul, zero_add,
        Matrix.neg_mul, hSchur, neg_add_cancel]
  have hM1rk : M1.rank = 2 * p + 3 := by
    have h := iteratedTwisted_rank p hp 1
    simpa [iterMat, iterTau, M1, add_comm] using h
  calc (mPlusMat p).rank
      = (L * mPlusMat p * R).rank := by
        rw [rank_mul_eq_left_of_isUnit _ hR, rank_mul_eq_right_of_isUnit hL]
    _ = (Matrix.fromBlocks M1 0 0 (0 : Matrix (Fin 1) (Fin 1) ℝ)).rank := by rw [hblock]
    _ = M1.rank + (0 : Matrix (Fin 1) (Fin 1) ℝ).rank := rank_fromBlocks_zero _ _
    _ = 2 * p + 3 := by rw [hM1rk, Matrix.rank_zero, add_zero]

/-! ## 4. Theorem B — Doubly-Bordered Family M^{++}_{3, 2p} (ALL p >= 3, even d = 2p + 4 >= 10) -/

/-- Lift borderA / borderB to block 0 of (Fin 3 × Fin (2p)) ⊕ Fin 1. -/
def liftA (p : ℕ) : (Fin 3 × Fin (2 * p)) ⊕ Fin 1 → ℝ
  | Sum.inl (blk, i) => if blk.val = 0 then borderA p i else 0
  | Sum.inr _ => 0

def liftB (p : ℕ) : (Fin 3 × Fin (2 * p)) ⊕ Fin 1 → ℝ
  | Sum.inl (blk, j) => if blk.val = 0 then borderB p j else 0
  | Sum.inr _ => 0

/-- The (6p + 3) x (6p + 3) matrix M^{++}_{3, 2p} = [[M^+, 0, v], [u^T, 1, 0], [0, 1, 1]]. -/
def mPlusPlusMat (p : ℕ) :
    Matrix (((Fin 3 × Fin (2 * p)) ⊕ Fin 1) ⊕ Fin 2)
           (((Fin 3 × Fin (2 * p)) ⊕ Fin 1) ⊕ Fin 2) ℝ :=
  let Mp := mPlusMat p
  let P : Matrix (Fin 2) ((Fin 3 × Fin (2 * p)) ⊕ Fin 1) ℝ :=
    Matrix.of fun r x ↦ if r.val = 0 then liftA p x else 0
  let Q : Matrix ((Fin 3 × Fin (2 * p)) ⊕ Fin 1) (Fin 2) ℝ :=
    Matrix.of fun y c ↦ if c.val = 1 then liftB p y else 0
  let D : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun r c ↦ if r.val = 0 ∧ c.val = 1 then 0 else 1
  Matrix.fromBlocks Mp (Mp * Q) (P * Mp) D

lemma circulant_shiftHalf_comp (p : ℕ) (i j : Fin (2 * p)) :
    circulantC2k p (shiftHalf p i) j = 1 - circulantC2k p i j := by
  let xi := (sumEquivFin2k p).symm i
  let xj := (sumEquivFin2k p).symm j
  have h1 : circulantC2k p i j = tournamentMatrix (transTournament p) xi xj := by
    rw [tournamentMatrix_trans_eq_C2k, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have h2 : circulantC2k p (shiftHalf p i) j =
      tournamentMatrix (transTournament p) (Equiv.sumComm _ _ xi) xj := by
    simp only [xi, xj, shiftHalf, Equiv.trans_apply, tournamentMatrix_trans_eq_C2k,
      Equiv.apply_symm_apply]
  rw [h1, h2]
  cases xi with
  | inl a =>
    simpa [Equiv.sumComm] using tournamentMatrix_row_comp (isTournament_trans p) a xj
  | inr a =>
    have hcomp := tournamentMatrix_row_comp (isTournament_trans p) a xj
    simp only [Equiv.sumComm_apply, Sum.swap_inr]
    linarith

lemma sum_borderA {p : ℕ} (hp : 3 ≤ p) : ∑ i : Fin (2 * p), borderA p i = 1 := by
  have h0 : (⟨0, by omega⟩ : Fin (2 * p)) ∈ Finset.univ := Finset.mem_univ _
  rw [← Finset.add_sum_erase _ _ h0]
  have h1 : (⟨1, by omega⟩ : Fin (2 * p)) ∈ Finset.univ.erase ⟨0, by omega⟩ := by
    simp [Fin.ext_iff]
  rw [← Finset.add_sum_erase _ _ h1]
  have h2 : (⟨2, by omega⟩ : Fin (2 * p)) ∈
      (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩ := by
    simp [Fin.ext_iff]
  rw [← Finset.add_sum_erase _ _ h2]
  have hrest :
      ∑ i ∈ ((Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩).erase ⟨2, by omega⟩,
        borderA p i = 0 := by
    apply Finset.sum_eq_zero; intro i hi
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
    have hne2 : i.val ≠ 2 := fun h ↦ hi.1 (Fin.ext h)
    have hne1 : i.val ≠ 1 := fun h ↦ hi.2.1 (Fin.ext h)
    have hne0 : i.val ≠ 0 := fun h ↦ hi.2.2 (Fin.ext h)
    simp [borderA, hne0, hne1, hne2]
  rw [hrest, add_zero]; simp [borderA]

lemma sum_borderB {p : ℕ} (hp : 3 ≤ p) : ∑ j : Fin (2 * p), borderB p j = 1 := by
  have h0 : (⟨0, by omega⟩ : Fin (2 * p)) ∈ Finset.univ := Finset.mem_univ _
  rw [← Finset.add_sum_erase _ _ h0]
  have h1 : (⟨1, by omega⟩ : Fin (2 * p)) ∈ Finset.univ.erase ⟨0, by omega⟩ := by
    simp [Fin.ext_iff]
  rw [← Finset.add_sum_erase _ _ h1]
  have h2 : (⟨p + 2, by omega⟩ : Fin (2 * p)) ∈
      (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩ := by
    simp [Fin.ext_iff]
  rw [← Finset.add_sum_erase _ _ h2]
  have hrest :
      ∑ j ∈ ((Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩).erase ⟨p + 2, by omega⟩,
        borderB p j = 0 := by
    apply Finset.sum_eq_zero; intro j hj
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
    have hnem : j.val ≠ p + 2 := fun h ↦ hj.1 (Fin.ext h)
    have hne1 : j.val ≠ 1 := fun h ↦ hj.2.1 (Fin.ext h)
    have hne0 : j.val ≠ 0 := fun h ↦ hj.2.2 (Fin.ext h)
    simp [borderB, hne0, hne1, hnem]
  rw [hrest, add_zero]
  have hm2_0 : p + 2 ≠ 0 := by omega
  have hm2_1 : p + 2 ≠ 1 := by omega
  simp [borderB, hm2_0, hm2_1]

theorem mPlusPlusMat_zero_one {p : ℕ} (hp : 3 ≤ p) : IsZeroOne (mPlusPlusMat p) := by
  have hMp := mPlusMat_zero_one p
  intro x y
  cases x with
  | inl xi =>
    cases y with
    | inl yj => exact hMp xi yj
    | inr c =>
      simp only [mPlusPlusMat, Matrix.fromBlocks_apply₁₂, Matrix.mul_apply, Matrix.of_apply]
      by_cases hc : c.val = 1
      · simp only [hc, ↓reduceIte, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_three]
        have hsum_eq :
            (∑ x : Fin (2 * p), mPlusMat p xi (Sum.inl (0, x)) * liftB p (Sum.inl (0, x))) +
            (∑ x : Fin (2 * p), mPlusMat p xi (Sum.inl (1, x)) * liftB p (Sum.inl (1, x))) +
            (∑ x : Fin (2 * p), mPlusMat p xi (Sum.inl (2, x)) * liftB p (Sum.inl (2, x))) +
            (∑ x : Fin 1, mPlusMat p xi (Sum.inr x) * liftB p (Sum.inr x)) =
            ∑ x : Fin (2 * p), mPlusMat p xi (Sum.inl (0, x)) * borderB p x := by
          simp [liftB]
        rw [hsum_eq]
        cases xi with
        | inl pblk =>
          rcases pblk with ⟨blk, i⟩
          fin_cases blk
          · have hv := border_v_val hp i
            simp only [mPlusMat, Matrix.fromBlocks_apply₁₁, twistedOp, Matrix.of_apply]
            simp [hv]; tauto
          · simp [mPlusMat, twistedOp]
          · have hv := border_v_val hp i
            simp only [mPlusMat, Matrix.fromBlocks_apply₁₁, twistedOp, Matrix.of_apply]
            simp [hv]; tauto
        | inr a =>
          simp [mPlusMat, sum_borderB hp]
      · simp [hc]
  | inr r =>
    cases y with
    | inl yj =>
      simp only [mPlusPlusMat, Matrix.fromBlocks_apply₂₁, Matrix.mul_apply, Matrix.of_apply]
      by_cases hr : r.val = 0
      · simp only [hr, ↓reduceIte, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_three]
        have hsum_eq :
            (∑ x : Fin (2 * p), liftA p (Sum.inl (0, x)) * mPlusMat p (Sum.inl (0, x)) yj) +
            (∑ x : Fin (2 * p), liftA p (Sum.inl (1, x)) * mPlusMat p (Sum.inl (1, x)) yj) +
            (∑ x : Fin (2 * p), liftA p (Sum.inl (2, x)) * mPlusMat p (Sum.inl (2, x)) yj) +
            (∑ x : Fin 1, liftA p (Sum.inr x) * mPlusMat p (Sum.inr x) yj) =
            ∑ x : Fin (2 * p), borderA p x * mPlusMat p (Sum.inl (0, x)) yj := by
          simp [liftA]
        rw [hsum_eq]
        cases yj with
        | inl pblk =>
          rcases pblk with ⟨blk, j⟩
          fin_cases blk
          · have hu := border_u_val hp j
            simp only [mPlusMat, Matrix.fromBlocks_apply₁₁, twistedOp, Matrix.of_apply]
            simp [hu]; tauto
          · simp only [mPlusMat, Matrix.fromBlocks_apply₁₁, twistedOp, Matrix.of_apply]
            simp only [Fin.val_zero, Fin.val_one, and_self, ↓reduceIte]
            simp_rw [circulant_shiftHalf_comp p, mul_sub, mul_one, Finset.sum_sub_distrib,
              sum_borderA hp, border_u_val hp j]
            split_ifs <;> norm_num
          · simp [mPlusMat, twistedOp]
        | inr a =>
          simp [mPlusMat]
      · simp [hr]
    | inr c =>
      simp only [mPlusPlusMat, Matrix.fromBlocks_apply₂₂, Matrix.of_apply]
      split_ifs <;> simp

theorem mPlusPlusMat_diag_isolation {p : ℕ} (hp : 3 ≤ p) :
    IsIsolationSet (mPlusPlusMat p) (diagSet (((Fin 3 × Fin (2 * p)) ⊕ Fin 1) ⊕ Fin 2)) := by
  have hMp := mPlusMat_diag_isolation p (by omega)
  constructor
  · intro q hq
    rcases Finset.mem_image.mp hq with ⟨x, _, rfl⟩
    cases x with
    | inl xi =>
      exact hMp.1 (xi, xi) (Finset.mem_image.mpr ⟨xi, Finset.mem_univ _, rfl⟩)
    | inr r =>
      fin_cases r <;> simp [mPlusPlusMat]
  · intro q₁ hq₁ q₂ hq₂ hne
    rcases Finset.mem_image.mp hq₁ with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hq₂ with ⟨y, _, rfl⟩
    have hxy : x ≠ y := fun h ↦ hne (by rw [h])
    refine ⟨hxy, hxy, ?_⟩
    rintro ⟨h1, h2⟩
    cases x with
    | inl xi =>
      cases y with
      | inl yj =>
        have hne' : xi ≠ yj := fun h ↦ hxy (by rw [h])
        exact (hMp.2 (xi, xi) (Finset.mem_image.mpr ⟨xi, Finset.mem_univ _, rfl⟩)
          (yj, yj) (Finset.mem_image.mpr ⟨yj, Finset.mem_univ _, rfl⟩)
          (fun h ↦ hne' (Prod.mk.inj h).1)).2.2 ⟨h1, h2⟩
      | inr c =>
        fin_cases c
        · simp [mPlusPlusMat, Matrix.mul_apply] at h1
        · simp [mPlusPlusMat, Matrix.mul_apply] at h2
    | inr r =>
      cases y with
      | inl yj =>
        fin_cases r
        · simp [mPlusPlusMat, Matrix.mul_apply] at h2
        · simp [mPlusPlusMat, Matrix.mul_apply] at h1
      | inr c =>
        fin_cases r <;> fin_cases c
        · exact hxy rfl
        · simp [mPlusPlusMat] at h1
        · simp [mPlusPlusMat] at h2
        · exact hxy rfl

/-- MAIN THEOREM B: For EVERY p >= 3 (even d = 2p + 4 >= 10),
M^{++}_{3, 2p} has size (6p + 3) x (6p + 3), exact real rank 2p + 4, and isolation set 6p + 3 = 3d - 9! -/
theorem mPlusPlusMat_rank {p : ℕ} (hp : 3 ≤ p) : (mPlusPlusMat p).rank = 2 * p + 4 := by
  let Mp := mPlusMat p
  let P : Matrix (Fin 2) ((Fin 3 × Fin (2 * p)) ⊕ Fin 1) ℝ :=
    Matrix.of fun r x ↦ if r.val = 0 then liftA p x else 0
  let Q : Matrix ((Fin 3 × Fin (2 * p)) ⊕ Fin 1) (Fin 2) ℝ :=
    Matrix.of fun y c ↦ if c.val = 1 then liftB p y else 0
  let D : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun r c ↦ if r.val = 0 ∧ c.val = 1 then 0 else 1
  let L : Matrix (((Fin 3 × Fin (2 * p)) ⊕ Fin 1) ⊕ Fin 2)
                 (((Fin 3 × Fin (2 * p)) ⊕ Fin 1) ⊕ Fin 2) ℝ :=
    Matrix.fromBlocks 1 0 (-P) 1
  let R : Matrix (((Fin 3 × Fin (2 * p)) ⊕ Fin 1) ⊕ Fin 2)
                 (((Fin 3 × Fin (2 * p)) ⊕ Fin 1) ⊕ Fin 2) ℝ :=
    Matrix.fromBlocks 1 (-Q) 0 1
  have hL : IsUnit L := by
    refine ⟨⟨L, Matrix.fromBlocks 1 0 P 1, ?_, ?_⟩, rfl⟩ <;>
    · rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
  have hR : IsUnit R := by
    refine ⟨⟨R, Matrix.fromBlocks 1 Q 0 1, ?_, ?_⟩, rfl⟩ <;>
    · rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
  let J2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  have hblock : L * mPlusPlusMat p * R = Matrix.fromBlocks Mp 0 0 J2 := by
    have hdef : mPlusPlusMat p = Matrix.fromBlocks Mp (Mp * Q) (P * Mp) D := rfl
    rw [hdef]
    simp only [L, R, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
      Matrix.mul_zero, add_zero, zero_add]
    congr 1
    · ext i c; simp
    · ext r j; simp
    · have hPQ : (-P * Mp + P * Mp) * -Q + (-P * (Mp * Q) + D) = D - P * (Mp * Q) := by
        rw [Matrix.neg_mul, neg_add_cancel, Matrix.zero_mul, zero_add, add_comm, Matrix.neg_mul,
          sub_eq_add_neg]
      rw [hPQ]
      ext r c
      simp only [J2, D, P, Q, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply]
      fin_cases r <;> fin_cases c
      · simp
      · simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, and_self, zero_sub, mul_ite, mul_zero]
        have hsum_red :
            (∑ x : (Fin 3 × Fin (2 * p)) ⊕ Fin 1,
              liftA p x * ∑ y : (Fin 3 × Fin (2 * p)) ⊕ Fin 1, Mp x y * liftB p y) =
            ∑ i : Fin (2 * p), borderA p i * ∑ j : Fin (2 * p), circulantC2k p i j * borderB p j := by
          simp [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_three, liftA, liftB]
          refine Finset.sum_congr rfl fun i _ ↦ congrArg (borderA p i * ·) ?_
          refine Finset.sum_congr rfl fun j _ ↦ congrArg (· * borderB p j) ?_
          simp [Mp, mPlusMat, twistedOp]
        rw [hsum_red]
        have hswap :
            (∑ i : Fin (2 * p), borderA p i * ∑ j : Fin (2 * p), circulantC2k p i j * borderB p j) =
            ∑ j : Fin (2 * p), (∑ i : Fin (2 * p), borderA p i * circulantC2k p i j) * borderB p j := by
          simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
        rw [hswap, border_schur_scalar hp]
        norm_num
      · simp
      · simp
  calc (mPlusPlusMat p).rank
      = (L * mPlusPlusMat p * R).rank := by
        rw [rank_mul_eq_left_of_isUnit _ hR, rank_mul_eq_right_of_isUnit hL]
    _ = (Matrix.fromBlocks Mp 0 0 J2).rank := by rw [hblock]
    _ = Mp.rank + J2.rank := rank_fromBlocks_zero _ _
    _ = (2 * p + 3) + 1 := by rw [mPlusMat_rank p (by omega), rank_allOnes (by omega)]
    _ = 2 * p + 4 := by omega

end ParnasShraibman.HigherD

#print axioms ParnasShraibman.HigherD.iteratedTwisted_zero_one
#print axioms ParnasShraibman.HigherD.iteratedTwisted_diag_isolation
#print axioms ParnasShraibman.HigherD.iteratedTwisted_rank
#print axioms ParnasShraibman.HigherD.mPlusMat_zero_one
#print axioms ParnasShraibman.HigherD.mPlusMat_diag_isolation
#print axioms ParnasShraibman.HigherD.mPlusMat_rank
#print axioms ParnasShraibman.HigherD.mPlusPlusMat_zero_one
#print axioms ParnasShraibman.HigherD.mPlusPlusMat_diag_isolation
#print axioms ParnasShraibman.HigherD.mPlusPlusMat_rank
