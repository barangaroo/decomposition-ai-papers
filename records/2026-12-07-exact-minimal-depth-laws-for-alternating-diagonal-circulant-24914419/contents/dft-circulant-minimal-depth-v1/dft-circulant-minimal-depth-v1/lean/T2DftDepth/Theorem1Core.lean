import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.CharP.Basic
import Mathlib.Tactic

/-!
# Theorem 1 Core: Exact All-N Algebraic Backbone for Huhtanen–Perämäki Dominance

Formalizes the exact all-N algebraic core of Theorem 1:
1. Sherman–Morrison inverse of the rank-1 circulant perturbation `I_N + ε J_N`.
2. Exact determinant `det (-N (J_q - I_q)) = -N^q (q - 1)` over any commutative ring `R`,
   together with nonvanishing in characteristic 0 and characteristic `p ∤ N (q - 1)` for `N ≥ 4`.
3. Exact unitriangular determinant `det B_m = 1` and exact telescopic `O(S)` cancellation identity
   `∑ t, (t + 2) B_m(i, t) = δ_{i,0} + 1` for every `m ≥ 1`.
4. Exact `R_A` diagonal block determinant `S^(c(N-1) - q)` for all `N ≥ 4`.
5. Exact cyclic-arc arithmetic proving `t_m(2k + 1) = t_m(2k) + 1` for all `N ≥ 4` (even and odd)
   and all `k ≠ m < ⌊N/2⌋`, recovering the quotient matrix `Q_N = -N (J_q - I_q)`.
6. Full three-stage block-upper-triangular determinant assembly on `N(N - 1)` coordinates.
7. Explicit base cases `N = 2` (`det M_2 = -2`) and `N = 3` (closed-form symbolic `6 × 6`
   determinant via exact `3 × 3` Schur complement, and value `35 / 12` at `(1, 2, 3)`).
-/

namespace T2DftDepth

open Matrix Finset

section AllOnesAndShermanMorrison

/-- The `n × n` all-ones matrix `J_n` over a ring `R`. -/
def onesMat (R : Type*) [One R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun _ _ ↦ 1

@[simp]
lemma onesMat_apply {R : Type*} [One R] (n : ℕ) (i j : Fin n) :
    onesMat R n i j = 1 := rfl

lemma onesMat_mul_onesMat {R : Type*} [Semiring R] (n : ℕ) :
    onesMat R n * onesMat R n = (n : R) • onesMat R n := by
  ext i j
  simp [onesMat, Matrix.mul_apply]

/-- Sherman–Morrison inverse for the circulant perturbation `I_N + ε J_N`. -/
theorem sherman_morrison_circulant {K : Type*} [Field K] (N : ℕ) (ε : K)
    (h : 1 + (N : K) * ε ≠ 0) :
    ((1 : Matrix (Fin N) (Fin N) K) + ε • onesMat K N) *
      ((1 : Matrix (Fin N) (Fin N) K) - (ε / (1 + (N : K) * ε)) • onesMat K N) = 1 := by
  rw [mul_sub, mul_one, add_mul, one_mul, Matrix.mul_smul, Matrix.smul_mul,
    onesMat_mul_onesMat, smul_smul, smul_smul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, onesMat_apply,
    smul_eq_mul, mul_one]
  have h' : 1 + ε * (N : K) ≠ 0 := by rwa [mul_comm]
  field_simp [h, h']
  ring

end AllOnesAndShermanMorrison

section QuotientDeterminant

/-- The `q × q` quotient block `Q_N = -N (J_q - I_q)` from Step 3 of Theorem 1. -/
def QMat (R : Type*) [CommRing R] (N q : ℕ) : Matrix (Fin q) (Fin q) R :=
  (-(N : R)) • (onesMat R q - 1)

lemma QMat_eq_smul_one_add {R : Type*} [CommRing R] (N q : ℕ) :
    QMat R N q =
      (N : R) • ((1 : Matrix (Fin q) (Fin q) R) +
        Matrix.replicateCol Unit (fun _ : Fin q ↦ (-1 : R)) *
          Matrix.replicateRow Unit (fun _ : Fin q ↦ (1 : R))) := by
  ext i j
  simp [QMat, onesMat, Matrix.mul_apply, Matrix.one_apply]
  split_ifs <;> ring

/-- Exact closed-form determinant `det (-N (J_q - I_q)) = -N^q (q - 1)` over any commutative ring. -/
theorem det_QMat {R : Type*} [CommRing R] (N q : ℕ) :
    (QMat R N q).det = -((N : R) ^ q) * ((q : R) - 1) := by
  rw [QMat_eq_smul_one_add, Matrix.det_smul, Fintype.card_fin,
    Matrix.det_one_add_replicateCol_mul_replicateRow]
  have hdot : (fun _ : Fin q ↦ (1 : R)) ⬝ᵥ (fun _ : Fin q ↦ (-1 : R)) = -(q : R) := by
    simp [dotProduct]
  rw [hdot]
  ring

/-- Nonvanishing of `det Q_N` for all `N ≥ 4` (with `q = ⌊N/2⌋ ≥ 2`) in characteristic 0. -/
theorem det_QMat_ne_zero_charZero {K : Type*} [Field K] [CharZero K] (N : ℕ) (hN : 4 ≤ N) :
    (QMat K N (N / 2)).det ≠ 0 := by
  rw [det_QMat]
  have hN0 : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq : 2 ≤ N / 2 := by omega
  have hq1 : ((N / 2 : ℕ) : K) - 1 ≠ 0 := by
    intro h
    have hEq : ((N / 2 : ℕ) : K) = (1 : ℕ) := by simpa [sub_eq_zero] using h
    have hNat : N / 2 = 1 := Nat.cast_injective hEq
    omega
  exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hN0)) hq1

/-- Nonvanishing of `det Q_N` in prime characteristic `p` whenever `p ∤ N (⌊N/2⌋ - 1)`. -/
theorem det_QMat_ne_zero_charP {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (N : ℕ) (hN : 4 ≤ N) (hp : ¬ p ∣ N * (N / 2 - 1)) :
    (QMat K N (N / 2)).det ≠ 0 := by
  rw [det_QMat]
  have hq : 1 ≤ N / 2 := by omega
  have hcast : ((N / 2 : ℕ) : K) - 1 = (((N / 2 - 1 : ℕ) : ℕ) : K) := by
    rw [Nat.cast_sub hq, Nat.cast_one]
  rw [hcast]
  have hpN : ¬ p ∣ N := fun h ↦ hp (dvd_mul_of_dvd_left h _)
  have hpq : ¬ p ∣ (N / 2 - 1) := fun h ↦ hp (dvd_mul_of_dvd_right h _)
  have hN0 : (N : K) ≠ 0 := fun h ↦ hpN ((CharP.cast_eq_zero_iff K p N).mp h)
  have hq0 : ((N / 2 - 1 : ℕ) : K) ≠ 0 :=
    fun h ↦ hpq ((CharP.cast_eq_zero_iff K p (N / 2 - 1)).mp h)
  exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hN0)) hq0

end QuotientDeterminant

section BidiagonalSlice

/-- The `m × m` lower-unitriangular bidiagonal slice from Step 3.1:
column `t` is `e_t - e_{t+1}` for `t < m - 1` and `e_{m-1}` for `t = m - 1`. -/
def bidiagSlice (R : Type*) [CommRing R] (m : ℕ) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i t ↦
    if i.val = t.val then 1
    else if i.val = t.val + 1 then -1
    else 0

lemma bidiagSlice_blockTriangular {R : Type*} [CommRing R] (m : ℕ) :
    (bidiagSlice R m).BlockTriangular OrderDual.toDual := by
  intro i j hij
  have hlt : i.val < j.val := hij
  simp only [bidiagSlice, Matrix.of_apply]
  have h1 : i.val ≠ j.val := by omega
  have h2 : i.val ≠ j.val + 1 := by omega
  simp [h1, h2]

/-- Every bidiagonal slice `B_m` has exact determinant `1`. -/
theorem det_bidiagSlice {R : Type*} [CommRing R] (m : ℕ) :
    (bidiagSlice R m).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular (bidiagSlice R m) (bidiagSlice_blockTriangular m)]
  apply Finset.prod_eq_one
  intro i _
  simp [bidiagSlice]

/-- Exact telescopic `O(S)` cancellation identity of Step 3.2:
`∑_{t=0}^{m-1} (t + 2) B_m(i, t) = δ_{i,0} + 1` for every `i ∈ Fin m`. -/
theorem bidiagSlice_cancel_sum {R : Type*} [CommRing R] (m : ℕ) (i : Fin m) :
    ∑ t : Fin m, ((t.val + 2 : ℕ) : R) * bidiagSlice R m i t =
      (if i.val = 0 then (1 : R) else 0) + 1 := by
  by_cases hi : i.val = 0
  · simp only [hi, ↓reduceIte]
    have hsum : ∑ t : Fin m, ((t.val + 2 : ℕ) : R) * bidiagSlice R m i t =
        ((i.val + 2 : ℕ) : R) * bidiagSlice R m i i := by
      apply Finset.sum_eq_single i
      · intro t _ hti
        have hne : t.val ≠ i.val := fun h ↦ hti (Fin.ext h)
        have h1 : i.val ≠ t.val := by omega
        have h2 : i.val ≠ t.val + 1 := by omega
        simp [bidiagSlice, h1, h2]
      · intro h; exact (h (Finset.mem_univ i)).elim
    rw [hsum, hi]
    simp [bidiagSlice]
    ring
  · simp only [hi, ↓reduceIte, zero_add]
    let iprev : Fin m := ⟨i.val - 1, by omega⟩
    have hne_pair : iprev ≠ i := by
      intro h
      have hv := congrArg Fin.val h
      dsimp [iprev] at hv
      omega
    have hsum : ∑ t : Fin m, ((t.val + 2 : ℕ) : R) * bidiagSlice R m i t =
        ((i.val + 2 : ℕ) : R) * bidiagSlice R m i i +
        ((iprev.val + 2 : ℕ) : R) * bidiagSlice R m i iprev := by
      rw [← Finset.sum_subset (s₁ := {i, iprev}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hne_pair.symm]
      · intro t _ ht
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
        have h1 : i.val ≠ t.val := fun h ↦ ht.1 (Fin.ext h.symm)
        have h2 : i.val ≠ t.val + 1 := by
          intro h
          apply ht.2
          exact Fin.ext (by dsimp [iprev]; omega)
        simp [bidiagSlice, h1, h2]
    rw [hsum]
    have hdiag : bidiagSlice R m i i = 1 := by simp [bidiagSlice]
    have hsub : bidiagSlice R m i iprev = -1 := by
      have h2 : i.val = iprev.val + 1 := by dsimp [iprev]; omega
      simp [bidiagSlice, h2]
    rw [hdiag, hsub]
    have hcast : ((iprev.val + 2 : ℕ) : R) + 1 = ((i.val + 2 : ℕ) : R) := by
      rw [← Nat.cast_one, ← Nat.cast_add]
      congr 1
      dsimp [iprev]
      omega
    linear_combination -hcast

end BidiagonalSlice

section DiagABlock

/-- Diagonal entries of `Diag_A(S)` on `Fin c × Fin (N - 1)` from Step 2.1:
for `m < q` and the unique shift `s = N - 2` (corresponding to `2m - (N - 1) ≡ 2m + 1`),
the entry is `1` (`S / S`); for all other pairs `(m, s)`, the entry is `S`. -/
def diagAEntry {R : Type*} [CommRing R] (N : ℕ) (S : R)
    (idx : Fin ((N + 1) / 2) × Fin (N - 1)) : R :=
  if idx.1.val < N / 2 ∧ idx.2.val = N - 2 then 1 else S

/-- The `c(N - 1) × c(N - 1)` diagonal leading `R_A` block `Diag_A(S)`. -/
def diagAMat {R : Type*} [CommRing R] (N : ℕ) (S : R) :
    Matrix (Fin ((N + 1) / 2) × Fin (N - 1)) (Fin ((N + 1) / 2) × Fin (N - 1)) R :=
  Matrix.diagonal (diagAEntry N S)

/-- Exact determinant `det Diag_A(S) = S^(c(N - 1) - q)` for all `N ≥ 2`. -/
theorem det_diagAMat {R : Type*} [CommRing R] (N : ℕ) (hN : 2 ≤ N) (S : R) :
    (diagAMat N S).det = S ^ (((N + 1) / 2) * (N - 1) - N / 2) := by
  rw [diagAMat, Matrix.det_diagonal]
  rw [Fintype.prod_prod_type]
  have hrow : ∀ m : Fin ((N + 1) / 2),
      ∏ s : Fin (N - 1), diagAEntry N S (m, s) =
        if m.val < N / 2 then S ^ (N - 2) else S ^ (N - 1) := by
    intro m
    by_cases hm : m.val < N / 2
    · simp only [hm, ↓reduceIte]
      let s0 : Fin (N - 1) := ⟨N - 2, by omega⟩
      have hsplit : ∏ s : Fin (N - 1), diagAEntry N S (m, s) =
          diagAEntry N S (m, s0) * ∏ s ∈ Finset.univ.erase s0, diagAEntry N S (m, s) :=
        (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s0)).symm
      rw [hsplit]
      have hs0 : diagAEntry N S (m, s0) = 1 := by simp [diagAEntry, hm, s0]
      rw [hs0, one_mul]
      have hconst : ∀ s ∈ Finset.univ.erase s0, diagAEntry N S (m, s) = S := by
        intro s hs
        have hne : s ≠ s0 := (Finset.mem_erase.mp hs).1
        have hval : s.val ≠ N - 2 := fun h ↦ hne (Fin.ext (by simp [s0, h]))
        simp [diagAEntry, hval]
      rw [Finset.prod_congr rfl hconst, Finset.prod_const]
      congr 1
      rw [Finset.card_erase_of_mem (Finset.mem_univ s0), Finset.card_univ, Fintype.card_fin]
      omega
    · simp only [hm, ↓reduceIte]
      have hconst : ∀ s : Fin (N - 1), diagAEntry N S (m, s) = S := by
        intro s; simp [diagAEntry, hm]
      simp [hconst]
  simp_rw [hrow]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, ← pow_mul, ← pow_mul, ← pow_add]
  congr 1
  have hcard_lt : (Finset.univ.filter (fun m : Fin ((N + 1) / 2) ↦ m.val < N / 2)).card = N / 2 := by
    have hsub : Finset.univ.filter (fun m : Fin ((N + 1) / 2) ↦ m.val < N / 2) =
        Finset.image (fun x : Fin (N / 2) ↦ (⟨x.val, by omega⟩ : Fin ((N + 1) / 2))) Finset.univ := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h; exact ⟨⟨m.val, h⟩, Fin.ext rfl⟩
      · rintro ⟨x, rfl⟩; exact x.isLt
    rw [hsub, Finset.card_image_of_injective]
    · simp
    · intro x y h
      exact Fin.ext (by simpa using congrArg Fin.val h)
  have hcard_ge :
      (Finset.univ.filter (fun m : Fin ((N + 1) / 2) ↦ ¬ m.val < N / 2)).card =
        (N + 1) / 2 - N / 2 := by
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin ((N + 1) / 2))))
      (p := fun m : Fin ((N + 1) / 2) ↦ m.val < N / 2)
    rw [Finset.card_univ, Fintype.card_fin, hcard_lt] at htot
    omega
  rw [hcard_lt, hcard_ge]
  set q := N / 2
  set c := (N + 1) / 2
  have hqc : q ≤ c := by omega
  have hN1 : N - 1 = (N - 2) + 1 := by omega
  have hle_prod : q ≤ c * (N - 1) := by
    have : 1 ≤ N - 1 := by omega
    nlinarith
  have hcalc : (N - 2) * q + (N - 1) * (c - q) + q = c * (N - 1) := by
    have hsub : c = q + (c - q) := by omega
    calc (N - 2) * q + (N - 1) * (c - q) + q
        = ((N - 2) + 1) * q + (N - 1) * (c - q) := by ring
      _ = (N - 1) * q + (N - 1) * (c - q) := by rw [← hN1]
      _ = (N - 1) * (q + (c - q)) := by ring
      _ = (N - 1) * c := by rw [← hsub]
      _ = c * (N - 1) := by ring
  omega

end DiagABlock

section CyclicArcAndQuotientAssembly

/-- Cyclic arc index `t_m(x) ∈ {0, ..., N - 1}` measuring forward distance from `b_m = 2m + 1`
modulo `N` (Step 3.3 of Theorem 1). -/
def arcPos (N m x : ℕ) : ℕ :=
  (x + N - (2 * m + 1)) % N

/-- For all `N ≥ 4` (both even and odd!) and distinct `k ≠ m < ⌊N/2⌋`,
the even index `2k` lies strictly inside the open arc `1 ≤ t_m(2k) ≤ N - 3`,
and `2k + 1` is its immediate successor `t_m(2k + 1) = t_m(2k) + 1`. -/
theorem arcPos_bounds_and_succ (N : ℕ) (hN : 4 ≤ N) (m k : ℕ)
    (hm : m < N / 2) (hk : k < N / 2) (hkm : k ≠ m) :
    1 ≤ arcPos N m (2 * k) ∧
      arcPos N m (2 * k) ≤ N - 3 ∧
      arcPos N m (2 * k + 1) = arcPos N m (2 * k) + 1 := by
  unfold arcPos
  by_cases hlt : k < m
  · have hsub1 : 2 * k + N - (2 * m + 1) < N := by omega
    have hsub2 : 2 * k + 1 + N - (2 * m + 1) < N := by omega
    rw [Nat.mod_eq_of_lt hsub1, Nat.mod_eq_of_lt hsub2]
    omega
  · have hgt : m < k := by omega
    have hmod1 : (2 * k + N - (2 * m + 1)) % N = 2 * k - (2 * m + 1) := by
      have hrew : 2 * k + N - (2 * m + 1) = (2 * k - (2 * m + 1)) + N := by omega
      rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hmod2 : (2 * k + 1 + N - (2 * m + 1)) % N = 2 * k - 2 * m := by
      have hrew : 2 * k + 1 + N - (2 * m + 1) = (2 * k - 2 * m) + N := by omega
      rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod1, hmod2]
    omega

/-- Exact `O(1)` coordinate of `ζ^(m)` on `u_k = E_{2k+1, 2k}` from Step 3.3:
`0` if `k = m`, and `(1 + t(2k)) - (1 + t(2k+1)) - (1 + (N - 2)) = -N` if `k ≠ m`. -/
def zetaQuotientEntry (R : Type*) [CommRing R] (N : ℕ) (k m : Fin (N / 2)) : R :=
  if k = m then 0
  else ((1 + arcPos N m.val (2 * k.val) : ℕ) : R) -
       ((1 + arcPos N m.val (2 * k.val + 1) : ℕ) : R) -
       ((1 + (N - 2) : ℕ) : R)

/-- The Step 3.3 quotient matrix `zetaQuotientEntry` equals `Q_N = -N (J_q - I_q)` identically
for all `N ≥ 4`. -/
theorem zetaQuotient_eq_QMat {R : Type*} [CommRing R] (N : ℕ) (hN : 4 ≤ N) :
    Matrix.of (zetaQuotientEntry R N) = QMat R N (N / 2) := by
  ext k m
  simp only [Matrix.of_apply, zetaQuotientEntry, QMat, Matrix.smul_apply, Matrix.sub_apply,
    onesMat_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hkm : k = m
  · simp [hkm]
  · simp only [hkm, ↓reduceIte]
    have hval : k.val ≠ m.val := fun h ↦ hkm (Fin.ext h)
    have ⟨_, _, hsucc⟩ := arcPos_bounds_and_succ N hN m.val k.val m.isLt k.isLt hval
    rw [hsucc]
    have hN2 : 2 ≤ N := by omega
    push_cast [Nat.cast_sub hN2]
    ring

/-- Full three-stage block-upper-triangular determinant assembly on the `N(N - 1)` off-diagonal
coordinates `R_A ⊕ (⨁_{m < q} R_{2m+1}^{\setminus 2m}) ⊕ U` for all `N ≥ 4`. -/
theorem det_block_reduction_allN {R : Type*} [CommRing R] (N : ℕ) (hN : 4 ≤ N) (S : R)
    (B₁ : Matrix (Fin ((N + 1) / 2) × Fin (N - 1))
      ((Fin (N - 2) × Fin (N / 2)) ⊕ Fin (N / 2)) R)
    (B₂ : Matrix (Fin (N - 2) × Fin (N / 2)) (Fin (N / 2)) R) :
    (Matrix.fromBlocks
      (diagAMat N S) B₁
      0 (Matrix.fromBlocks
          (Matrix.blockDiagonal (fun _ : Fin (N / 2) ↦ bidiagSlice R (N - 2))) B₂
          0 (Matrix.of (zetaQuotientEntry R N)))).det =
      -(S ^ (((N + 1) / 2) * (N - 1) - N / 2)) * ((N : R) ^ (N / 2)) * (((N / 2 : ℕ) : R) - 1) := by
  rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁]
  rw [det_diagAMat N (by omega) S]
  have hbd : (Matrix.blockDiagonal (fun _ : Fin (N / 2) ↦ bidiagSlice R (N - 2))).det = 1 := by
    rw [Matrix.det_blockDiagonal]
    apply Finset.prod_eq_one
    intro _ _
    exact det_bidiagSlice (N - 2)
  rw [hbd, one_mul, zetaQuotient_eq_QMat N hN, det_QMat]
  ring

end CyclicArcAndQuotientAssembly

section BaseCasesN2AndN3

/-- Explicit `2 × 2` leading matrix `M_2` at `Δ_0 = diag(1, 2)` and `a_0 = 0`,
ordered on off-diagonal coordinates `(E_{0,1}, E_{1,0})`. -/
def M2Mat : Matrix (Fin 2) (Fin 2) ℚ :=
  !![1 / 2, 1 / 2;
     2,     -2]

/-- Base case `N = 2`: `det M_2 = -2 ≠ 0`. -/
theorem det_M2_exact : M2Mat.det = -2 := by
  rw [M2Mat, Matrix.det_fin_two]
  norm_num

theorem det_M2_ne_zero : M2Mat.det ≠ 0 := by
  rw [det_M2_exact]
  norm_num

/-- Explicit `6 × 6` leading matrix `M_3(r₀, r₁, r₂)` at `Δ_0 = I_3`, `Δ_1 = diag(r₀, r₁, r₂)`,
`a_0 = 0`. Rows are ordered as `[(0,1), (0,2), (1,0), (1,2), (2,0), (2,1)]`;
columns are `[v^(0,1), v^(0,2), v^(1,1), v^(1,2), w^(0,1), w^(0,2)]`. -/
def M3Mat {K : Type*} [Field K] (r₀ r₁ r₂ : K) : Matrix (Fin 6) (Fin 6) K :=
  Matrix.of ![
    ![0, 1, 0,       r₀ / r₁, 1,  0],
    ![1, 0, r₀ / r₂, 0,       0,  1],
    ![1, 0, r₁ / r₀, 0,       -1, 0],
    ![0, 1, 0,       r₁ / r₂, -1, 1],
    ![0, 1, 0,       r₂ / r₀, 0,  -1],
    ![1, 0, r₂ / r₁, 0,       1,  -1]
  ]

private def M3RowPerm : Equiv.Perm (Fin 6) := Equiv.swap 0 1

private def M3ColPerm : Equiv.Perm (Fin 6) :=
  Equiv.swap (2 : Fin 6) 4 * Equiv.swap (3 : Fin 6) 5

/-- Base case `N = 3`: exact closed-form symbolic `6 × 6` determinant for all nonzero `r₀, r₁, r₂`
over any field `K` (proved via exact `3 × 3` Schur complement with unimodular pivot block). -/
theorem det_M3_symbolic {K : Type*} [Field K] (r₀ r₁ r₂ : K)
    (h₀ : r₀ ≠ 0) (h₁ : r₁ ≠ 0) (h₂ : r₂ ≠ 0) :
    (M3Mat r₀ r₁ r₂).det =
      -3 * (r₂ ^ 2 - r₀ * r₁) * (r₁ ^ 2 - r₀ * r₂) * (r₀ ^ 2 - r₁ * r₂) /
        (r₀ ^ 2 * r₁ ^ 2 * r₂ ^ 2) := by
  let e : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  let Mp : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) K :=
    ((M3Mat r₀ r₁ r₂).submatrix M3RowPerm M3ColPerm).submatrix e e
  have hdet_perm : Mp.det = -(M3Mat r₀ r₁ r₂).det := by
    have he : Mp.det = ((M3Mat r₀ r₁ r₂).submatrix M3RowPerm M3ColPerm).det :=
      Matrix.det_submatrix_equiv_self e _
    have hsplit : (M3Mat r₀ r₁ r₂).submatrix M3RowPerm M3ColPerm =
        ((M3Mat r₀ r₁ r₂).submatrix M3RowPerm id).submatrix id M3ColPerm := rfl
    rw [he, hsplit, Matrix.det_permute', Matrix.det_permute]
    have hs1 : Equiv.Perm.sign M3RowPerm = -1 := by
      simp [M3RowPerm, Equiv.Perm.sign_swap (by decide : (0 : Fin 6) ≠ 1)]
    have hs2 : Equiv.Perm.sign M3ColPerm = 1 := by
      simp [M3ColPerm, Equiv.Perm.sign_swap (by decide : (2 : Fin 6) ≠ 4),
        Equiv.Perm.sign_swap (by decide : (3 : Fin 6) ≠ 5)]
    rw [hs1, hs2]
    simp
  let A : Matrix (Fin 3) (Fin 3) K := !![1, 0, 0; 0, 1, 1; 1, 0, -1]
  let B : Matrix (Fin 3) (Fin 3) K := !![1, r₀ / r₂, 0; 0, 0, r₀ / r₁; 0, r₁ / r₀, 0]
  let C : Matrix (Fin 3) (Fin 3) K := !![0, 1, -1; 0, 1, 0; 1, 0, 1]
  let D : Matrix (Fin 3) (Fin 3) K := !![1, 0, r₁ / r₂; -1, 0, r₂ / r₀; -1, r₂ / r₁, 0]
  let Ainv : Matrix (Fin 3) (Fin 3) K := !![1, 0, 0; -1, 1, 1; 1, 0, -1]
  let S : Matrix (Fin 3) (Fin 3) K :=
    !![3,  2 * r₀ / r₂ - 2 * r₁ / r₀,          r₁ / r₂ - r₀ / r₁;
       0,  r₀ / r₂ - r₁ / r₀,                  r₂ / r₀ - r₀ / r₁;
       -3, -2 * r₀ / r₂ + r₂ / r₁ + r₁ / r₀,   0]
  have hMp : Mp = Matrix.fromBlocks A B C D := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Mp, e, M3Mat, M3RowPerm, M3ColPerm, A, B, C, D, finSumFinEquiv, Equiv.swap_apply_def]
  have hmul :
      Matrix.fromBlocks (1 : Matrix (Fin 3) (Fin 3) K) 0 (-(C * Ainv)) 1 *
        Matrix.fromBlocks A B C D =
      Matrix.fromBlocks A B 0 S := by
    rw [Matrix.fromBlocks_multiply]
    have h1 : Ainv * A = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Ainv, A, Matrix.mul_apply, Fin.sum_univ_three]
    have h2 : -(C * Ainv) * A + C = 0 := by
      rw [Matrix.neg_mul, Matrix.mul_assoc, h1, Matrix.mul_one, neg_add_cancel]
    have h3 : -(C * Ainv) * B + D = S := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Ainv, B, C, D, S] <;> ring
    rw [Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.one_mul, Matrix.zero_mul, add_zero,
      Matrix.one_mul, h2, Matrix.one_mul, h3]
  have hdet_Mp : Mp.det = A.det * S.det := by
    have hL : (Matrix.fromBlocks (1 : Matrix (Fin 3) (Fin 3) K) 0 (-(C * Ainv)) 1).det = 1 := by
      rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
    have := congrArg Matrix.det hmul
    rw [Matrix.det_mul, hL, one_mul, ← hMp, Matrix.det_fromBlocks_zero₂₁] at this
    exact this
  have hdetA : A.det = -1 := by
    rw [Matrix.det_fin_three]
    simp [A]
  have hdetS : S.det =
      -3 * (r₂ ^ 2 - r₀ * r₁) * (r₁ ^ 2 - r₀ * r₂) * (r₀ ^ 2 - r₁ * r₂) /
        (r₀ ^ 2 * r₁ ^ 2 * r₂ ^ 2) := by
    rw [Matrix.det_fin_three]
    simp [S]
    field_simp [h₀, h₁, h₂]
    ring
  rw [hdetA, hdetS] at hdet_Mp
  linear_combination hdet_perm - hdet_Mp

/-- Base case `N = 3` at `(1, 2, 3)` over `ℚ`: `det M_3(1, 2, 3) = 35 / 12 ≠ 0`. -/
theorem det_M3_at_123 : (M3Mat (1 : ℚ) 2 3).det = 35 / 12 := by
  rw [det_M3_symbolic (1 : ℚ) 2 3 (by norm_num) (by norm_num) (by norm_num)]
  norm_num

theorem det_M3_at_123_ne_zero : (M3Mat (1 : ℚ) 2 3).det ≠ 0 := by
  rw [det_M3_at_123]
  norm_num

end BaseCasesN2AndN3

end T2DftDepth
