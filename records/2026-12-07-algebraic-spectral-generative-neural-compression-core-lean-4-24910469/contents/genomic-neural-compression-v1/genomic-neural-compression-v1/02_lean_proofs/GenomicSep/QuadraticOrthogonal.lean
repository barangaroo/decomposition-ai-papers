import GenomicSep.Basic

/-!
# All-`n` Quadratic-Phase Hadamard Orthogonality & All-Cut Unfolding Theorem

Proves for EVERY `n : Nat` that any quadratic-phase matrix
`M(u, v) = (-1)^{q_L(u) ⊕ q_R(v) ⊕ ⟨u, B v⟩}` with `𝔽₂`-injective `B` satisfies exact
orthogonality `Mᵀ M = 2^n I`, and lifts this to arbitrary balanced bipartitions of a
quadratic form over `𝔽₂^{2n}`.
-/

namespace GenomicSep

/-- Matrix-vector product over `𝔽₂`: `(B v)_i = ⟨row_i(B), v⟩_𝔽₂`. -/
def matVecF2 (n : Nat) (B : Fin n → BoolVec n) (v : BoolVec n) : BoolVec n :=
  fun i ↦ dotF2 n (B i) v

theorem matVecF2_xor (n : Nat) (B : Fin n → BoolVec n) (v w : BoolVec n) :
    matVecF2 n B (xorVec v w) = xorVec (matVecF2 n B v) (matVecF2 n B w) := by
  funext i
  exact dotF2_xor_right n (B i) v w

/-- A binary matrix `B` is `𝔽₂`-injective if `B w = 0 → w = 0`. -/
def IsF2Injective (n : Nat) (B : Fin n → BoolVec n) : Prop :=
  ∀ w : BoolVec n, matVecF2 n B w = zeroVec n → w = zeroVec n

/-- Constructive decidable equality on `BoolVec n = Fin n → Bool`. -/
def decEqBoolVec (n : Nat) (v w : BoolVec n) : Decidable (v = w) :=
  match h : isZeroVec n (xorVec v w) with
  | true => isTrue ((xorVec_eq_zero_iff v w).mp ((isZeroVec_eq_true_iff n _).mp h))
  | false => isFalse (fun heq ↦ by
      have h1 : isZeroVec n (xorVec v w) = true :=
        (isZeroVec_eq_true_iff n _).mpr ((xorVec_eq_zero_iff v w).mpr heq)
      rw [h] at h1
      exact Bool.false_ne_true h1)

instance (n : Nat) : DecidableEq (BoolVec n) := decEqBoolVec n

/-- Integer-scaled quadratic-phase matrix `M(u, v) = (-1)^{q_L(u) ⊕ q_R(v) ⊕ ⟨u, B v⟩} ∈ {±1}`. -/
def quadPhaseMat (n : Nat) (qL qR : BoolVec n → Bool) (B : Fin n → BoolVec n)
    (u v : BoolVec n) : Int :=
  signBool (xor (xor (qL u) (qR v)) (dotF2 n u (matVecF2 n B v)))

/-- **Theorem 1 (All-`n` Quadratic-Phase Orthogonality)**:
    For every `n : Nat`, arbitrary diagonal phases `qL, qR`, and every `𝔽₂`-injective
    `B : Fin n → BoolVec n`, the `{±1}` matrix `M = quadPhaseMat n qL qR B` satisfies
    exact column orthogonality `Mᵀ M = 2^n I_{2^n}`. -/
theorem quadratic_phase_orthogonal (n : Nat) (qL qR : BoolVec n → Bool)
    (B : Fin n → BoolVec n) (hB : IsF2Injective n B) (v w : BoolVec n) :
    sumBoolVec n (fun u ↦ quadPhaseMat n qL qR B u v * quadPhaseMat n qL qR B u w) =
      if v = w then ((2 ^ n : Nat) : Int) else 0 := by
  have hprod : ∀ u : BoolVec n,
      quadPhaseMat n qL qR B u v * quadPhaseMat n qL qR B u w =
        signBool (xor (qR v) (qR w)) * signBool (dotF2 n u (matVecF2 n B (xorVec v w))) := by
    intro u
    unfold quadPhaseMat
    rw [← signBool_xor, ← signBool_xor]
    congr 1
    rw [matVecF2_xor, dotF2_xor_right]
    cases qL u <;> cases qR v <;> cases qR w <;>
      cases dotF2 n u (matVecF2 n B v) <;> cases dotF2 n u (matVecF2 n B w) <;> rfl
  rw [sumBoolVec_congr n _ _ hprod, sumBoolVec_mul_left, sumBoolVec_parity_dot]
  by_cases hvw : v = w
  · subst hvw
    have h0 : matVecF2 n B (xorVec v v) = zeroVec n := by
      rw [xorVec_self]
      funext i
      exact dotF2_zero_right n (B i)
    have hiz : isZeroVec n (matVecF2 n B (xorVec v v)) = true :=
      (isZeroVec_eq_true_iff n _).mpr h0
    simp [hiz, signBool_false]
  · have hne : matVecF2 n B (xorVec v w) ≠ zeroVec n := by
      intro hzero
      have hxv : xorVec v w = zeroVec n := hB (xorVec v w) hzero
      exact hvw ((xorVec_eq_zero_iff v w).mp hxv)
    have hiz : isZeroVec n (matVecF2 n B (xorVec v w)) = false := by
      cases hz : isZeroVec n (matVecF2 n B (xorVec v w))
      · rfl
      · exact False.elim (hne ((isZeroVec_eq_true_iff n _).mp hz))
    simp [hvw, hiz]

/-- Every entry of `quadPhaseMat` has exact unit square `M(u, v)^2 = 1`. -/
theorem quadPhaseMat_sq (n : Nat) (qL qR : BoolVec n → Bool) (B : Fin n → BoolVec n)
    (u v : BoolVec n) :
    quadPhaseMat n qL qR B u v * quadPhaseMat n qL qR B u v = 1 :=
  signBool_sq _

/-- **Balanced Bipartition Unfolding Lemma (All `n`)**:
    Given ANY quadratic form `Q : BoolVec (2 * n) → Bool` and ANY balanced split
    `combine : BoolVec n → BoolVec n → BoolVec (2 * n)` that decomposes
    `Q (combine u v) = qL u ⊕ qR v ⊕ ⟨u, B v⟩` with `𝔽₂`-injective cross-block `B`,
    the unfolded `2^n × 2^n` matrix `W(u, v) = (-1)^{Q (combine u v)}` satisfies
    exact orthogonality `Wᵀ W = 2^n I_{2^n}`! -/
theorem bipartition_unfolding_orthogonal (n : Nat)
    (Q : BoolVec (2 * n) → Bool)
    (combine : BoolVec n → BoolVec n → BoolVec (2 * n))
    (qL qR : BoolVec n → Bool)
    (B : Fin n → BoolVec n)
    (hdecomp : ∀ u v, Q (combine u v) = xor (xor (qL u) (qR v)) (dotF2 n u (matVecF2 n B v)))
    (hB : IsF2Injective n B) (v w : BoolVec n) :
    sumBoolVec n (fun u ↦ signBool (Q (combine u v)) * signBool (Q (combine u w))) =
      if v = w then ((2 ^ n : Nat) : Int) else 0 := by
  have hcongr : ∀ u, signBool (Q (combine u v)) * signBool (Q (combine u w)) =
      quadPhaseMat n qL qR B u v * quadPhaseMat n qL qR B u w := by
    intro u
    simp only [quadPhaseMat, hdecomp]
  rw [sumBoolVec_congr n _ _ hcongr]
  exact quadratic_phase_orthogonal n qL qR B hB v w

/-- Rectangular matrix-vector product `Bᵀ u` over `𝔽₂`, for `B : Fin n1 → BoolVec n2`. -/
def matTransposeVecF2 (n1 n2 : Nat) (B : Fin n1 → BoolVec n2) (u : BoolVec n1) : BoolVec n2 :=
  fun j ↦ dotF2 n1 u (fun i ↦ B i j)

theorem matTransposeVecF2_xor (n1 n2 : Nat) (B : Fin n1 → BoolVec n2) (u1 u2 : BoolVec n1) :
    matTransposeVecF2 n1 n2 B (xorVec u1 u2) =
      xorVec (matTransposeVecF2 n1 n2 B u1) (matTransposeVecF2 n1 n2 B u2) := by
  funext j
  rw [matTransposeVecF2, dotF2_comm, dotF2_xor_right]
  simp only [matTransposeVecF2, xorVec]
  rw [dotF2_comm n1 _ u1, dotF2_comm n1 _ u2]

/-- A rectangular `n1 × n2` binary matrix `B` has full row rank over `𝔽₂` iff `Bᵀ u = 0 → u = 0`. -/
def HasFullF2RowRank (n1 n2 : Nat) (B : Fin n1 → BoolVec n2) : Prop :=
  ∀ u : BoolVec n1, matTransposeVecF2 n1 n2 B u = zeroVec n2 → u = zeroVec n1

/-- Rectangular `2^{n1} × 2^{n2}` quadratic-phase unfolding matrix
    `M(u, v) = (-1)^{qL(u) ⊕ qR(v) ⊕ ⟨Bᵀ u, v⟩}` (for unbalanced cuts `n1 = s*m`, `n2 = (2K-s)*m`). -/
def rectQuadPhaseMat (n1 n2 : Nat) (qL : BoolVec n1 → Bool) (qR : BoolVec n2 → Bool)
    (B : Fin n1 → BoolVec n2) (u : BoolVec n1) (v : BoolVec n2) : Int :=
  signBool (xor (xor (qL u) (qR v)) (dotF2 n2 v (matTransposeVecF2 n1 n2 B u)))

/-- **Unbalanced-Cut Rectangular Row Orthogonality (All `n1, n2`)**:
    For EVERY `n1, n2 : Nat` (e.g., unbalanced TT cut `|S| = K - 2`, `n1 = (K-2)m`, `n2 = (K+2)m`),
    if `B : Fin n1 → BoolVec n2` has full `𝔽₂` row rank (`HasFullF2RowRank`), then the
    `2^{n1} × 2^{n2}` unfolding matrix `M` satisfies exact row orthogonality
    `M Mᵀ = 2^{n2} I_{2^{n1}}`! -/
theorem rectangular_quadPhase_row_orthogonal (n1 n2 : Nat)
    (qL : BoolVec n1 → Bool) (qR : BoolVec n2 → Bool)
    (B : Fin n1 → BoolVec n2) (hB : HasFullF2RowRank n1 n2 B) (u1 u2 : BoolVec n1) :
    sumBoolVec n2 (fun v ↦ rectQuadPhaseMat n1 n2 qL qR B u1 v * rectQuadPhaseMat n1 n2 qL qR B u2 v) =
      if u1 = u2 then ((2 ^ n2 : Nat) : Int) else 0 := by
  have hprod : ∀ v : BoolVec n2,
      rectQuadPhaseMat n1 n2 qL qR B u1 v * rectQuadPhaseMat n1 n2 qL qR B u2 v =
        signBool (xor (qL u1) (qL u2)) * signBool (dotF2 n2 v (matTransposeVecF2 n1 n2 B (xorVec u1 u2))) := by
    intro v
    unfold rectQuadPhaseMat
    rw [← signBool_xor, ← signBool_xor]
    congr 1
    rw [matTransposeVecF2_xor, dotF2_xor_right]
    cases qL u1 <;> cases qL u2 <;> cases qR v <;>
      cases dotF2 n2 v (matTransposeVecF2 n1 n2 B u1) <;>
      cases dotF2 n2 v (matTransposeVecF2 n1 n2 B u2) <;> rfl
  rw [sumBoolVec_congr n2 _ _ hprod, sumBoolVec_mul_left, sumBoolVec_parity_dot]
  by_cases hu : u1 = u2
  · subst hu
    have h0 : matTransposeVecF2 n1 n2 B (xorVec u1 u1) = zeroVec n2 := by
      rw [xorVec_self]
      funext j
      rw [matTransposeVecF2, dotF2_comm]
      exact dotF2_zero_right n1 _
    have hiz : isZeroVec n2 (matTransposeVecF2 n1 n2 B (xorVec u1 u1)) = true :=
      (isZeroVec_eq_true_iff n2 _).mpr h0
    simp [hiz, signBool_false]
  · have hne : matTransposeVecF2 n1 n2 B (xorVec u1 u2) ≠ zeroVec n2 := by
      intro hzero
      have hxu : xorVec u1 u2 = zeroVec n1 := hB (xorVec u1 u2) hzero
      exact hu ((xorVec_eq_zero_iff u1 u2).mp hxu)
    have hiz : isZeroVec n2 (matTransposeVecF2 n1 n2 B (xorVec u1 u2)) = false := by
      cases hz : isZeroVec n2 (matTransposeVecF2 n1 n2 B (xorVec u1 u2))
      · rfl
      · exact False.elim (hne ((isZeroVec_eq_true_iff n2 _).mp hz))
    simp [hu, hiz]

end GenomicSep
