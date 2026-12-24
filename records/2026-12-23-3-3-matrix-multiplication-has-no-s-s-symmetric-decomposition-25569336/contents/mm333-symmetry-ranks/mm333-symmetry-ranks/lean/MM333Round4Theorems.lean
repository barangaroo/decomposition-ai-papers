import Mathlib

/-!
# Formalizations for 3 × 3 Matrix Multiplication

Standalone Lean 4.37 (Mathlib) kernel-checked formalization of:

1. **Universal `char K ≠ 3` Cartan 3-Form Bound (Theorem 1 of the paper)**:
   For *every* field `K` with `(3 : K) ≠ 0` (including `ℂ`, `ℝ`, `ℚ`, and `ZMod p` for every
   prime `p ≠ 3`, with *no* algebraic-closure hypothesis) and *every* `C_3`-invariant bilinear
   decomposition of `⟨3, 3, 3⟩` over `K` into `m` fixed cubes and `k` free `C_3`-orbits:
   * `non_scalar_ad_four_indep`: every non-scalar `X : Matrix (Fin 3) (Fin 3) K` admits four
     matrices `B_0, B_1, B_2, B_3` whose commutators `[X, B_t]` are linearly independent
     (`rank(ad_X) ≥ 4`), proved via a two-case cyclic/block basis `{v, Xv, w}` and constant
     unimodular `4 × 4` submatrices of `ad_M`;
   * `cartan_c3_k_ge_four`: `4 ≤ k` and `12 ≤ m + 3 * k`, directly from the trilinear trace
     identity (`IsC3DecompK`) and from the 729 Brent equations (`IsC3BrentTraceK`).
   Together with `MM333Round3Theorems.char3_c3_cartan_k_ge_four` over `ZMod 3`, this covers
   every field with `3 ≠ 0` and `ZMod 3`, but not other fields of characteristic 3.

2. **Exact Constructive Witnesses (Kernel-Checked by `decide +kernel`)**:
   * **Exact `K × C_3`-Invariant Rank-25 Scheme over `ℤ[1/2]` (Proposition 1 of the paper):**
     `kxc3_brent_16_int` verifies all 729 scaled Brent equations `= 16 • ⟨3, 3, 3⟩` over `ℤ`,
     `kxc3_brent_commRing` transfers the exact rank-25 scheme to every `[CommRing R]` in which
     `(2 : R)` is invertible (including `ℚ`, `ℝ`, `ℂ`, and every `ZMod p` for odd prime `p`),
     and `kxc3_invariant_12` + `kxc3_perm_bijective` verify exact 12-element `K × C_3`
     rank-1 tensor multiset invariance over `ℤ` (and hence over every such ring `R`).
   * **Exact Rank-8 `ℤ` Witness for Smirnov's Leading Tangent Error `E_1` (auxiliary; not used in the paper):**
     `smirnovE1_rank8_int` verifies all 729 entries of `E_1` over `ℤ` with entries in
     `{-2, -1, 0, 1}` (`smirnovE1_entries_bounded`), and `smirnovE1_rank8_commRing` transfers
     the upper bound `R_R(E_1) ≤ 8` to every commutative ring `R`.
-/

open Matrix Finset

namespace MM333Round4Theorems

/-! ## Part 1: Universal `char K ≠ 3` Cartan 3-Form Bound (`4 ≤ k`, `12 ≤ m + 3 * k`) -/

section UniversalCartan

/-- Frobenius entrywise pairing `⟪X, A⟫ = ∑ i j, X i j * A i j`. -/
def pair {R : Type*} [CommRing R] {n : ℕ} (X A : Matrix (Fin n) (Fin n) R) : R :=
  ∑ i, ∑ j, X i j * A i j

/-- A `C_3`-invariant trilinear decomposition of `⟨3, 3, 3⟩` over a field `K` into
`m` fixed cubes `u_r^{\otimes 3}` and `k` free `C_3`-orbits `(a_s, b_s, c_s)`. -/
def IsC3DecompK {K : Type*} [Field K] (m k : ℕ)
    (u : Fin m → Matrix (Fin 3) (Fin 3) K)
    (a b c : Fin k → Matrix (Fin 3) (Fin 3) K) : Prop :=
  ∀ A B C : Matrix (Fin 3) (Fin 3) K,
    (A * B * C).trace =
      (∑ r : Fin m, pair (u r) A * pair (u r) B * pair (u r) C) +
      (∑ s : Fin k,
        (pair (a s) A * pair (b s) B * pair (c s) C +
         pair (b s) A * pair (c s) B * pair (a s) C +
         pair (c s) A * pair (a s) B * pair (b s) C))

/-- Trace-convention 729 Brent equations for a `C_3`-invariant family of `m + 3 * k` terms. -/
def IsC3BrentTraceK {K : Type*} [Field K] (m k : ℕ)
    (u : Fin m → Matrix (Fin 3) (Fin 3) K)
    (a b c : Fin k → Matrix (Fin 3) (Fin 3) K) : Prop :=
  ∀ i j l p q r : Fin 3,
    (∑ t : Fin m, u t i j * u t l p * u t q r) +
    (∑ s : Fin k,
      (a s i j * b s l p * c s q r +
       b s i j * c s l p * a s q r +
       c s i j * a s l p * b s q r)) =
    if j = l ∧ p = q ∧ r = i then 1 else 0

private lemma pair_triple_expand {K : Type*} [Field K]
    (X Y Z A B C : Matrix (Fin 3) (Fin 3) K) :
    pair X A * pair Y B * pair Z C =
      ∑ i, ∑ j, ∑ l, ∑ p, ∑ q, ∑ r,
        A i j * B l p * C q r * (X i j * Y l p * Z q r) := by
  unfold pair
  rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc (X i j * A i j * ∑ l, ∑ p, Y l p * B l p) * ∑ q, ∑ r, Z q r * C q r
      = (∑ l, ∑ p, X i j * A i j * (Y l p * B l p)) * ∑ q, ∑ r, Z q r * C q r := by
        simp only [Finset.mul_sum]
    _ = ∑ l, ∑ p, ∑ q, ∑ r, A i j * B l p * C q r * (X i j * Y l p * Z q r) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by ring

private lemma sum_comm6 {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    (f : ι → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → K) :
    (∑ t : ι, ∑ i, ∑ j, ∑ l, ∑ p, ∑ q, ∑ r, f t i j l p q r) =
      ∑ i, ∑ j, ∑ l, ∑ p, ∑ q, ∑ r, ∑ t : ι, f t i j l p q r := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_comm

private lemma trace_abc_expand {K : Type*} [Field K] (A B C : Matrix (Fin 3) (Fin 3) K) :
    (A * B * C).trace =
      ∑ i, ∑ j, ∑ l, ∑ p, ∑ q, ∑ r,
        A i j * B l p * C q r * (if j = l ∧ p = q ∧ r = i then (1 : K) else 0) := by
  have h1 : (A * B * C).trace =
      ∑ i, ∑ q, ∑ j, A i j * B j q * C q i := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
  rw [h1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  trans (∑ l, ∑ p, ∑ q, ∑ r,
      if l = j then if q = p then if r = i then A i j * B l p * C q r else 0 else 0 else 0)
  · simp [Finset.sum_ite_eq']
  · refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun p _ ↦
      Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases h1 : j = l <;> by_cases h2 : p = q <;> by_cases h3 : r = i
    · subst h1; subst h2; subst h3; simp
    · simp [h1, h2, h3]
    · simp [h1, h2, Ne.symm h2, h3]
    · simp [h1, h2, Ne.symm h2, h3]
    · simp [h1, Ne.symm h1, h2, h3]
    · simp [h1, Ne.symm h1, h2, h3]
    · simp [h1, Ne.symm h1, h2, h3]
    · simp [h1, Ne.symm h1, h2, h3]

/-- The 729 trace-convention Brent equations imply the trilinear trace identity over any field `K`. -/
theorem isC3DecompK_of_brentTraceK {K : Type*} [Field K] {m k : ℕ}
    {u : Fin m → Matrix (Fin 3) (Fin 3) K}
    {a b c : Fin k → Matrix (Fin 3) (Fin 3) K}
    (hb : IsC3BrentTraceK m k u a b c) :
    IsC3DecompK m k u a b c := by
  intro A B C
  rw [trace_abc_expand]
  simp_rw [pair_triple_expand, ← Finset.sum_add_distrib, sum_comm6, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun p _ ↦
    Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  have hterm :
      (∑ t : Fin m, A i j * B l p * C q r * (u t i j * u t l p * u t q r)) +
      (∑ s : Fin k,
        (A i j * B l p * C q r * (a s i j * b s l p * c s q r) +
         A i j * B l p * C q r * (b s i j * c s l p * a s q r) +
         A i j * B l p * C q r * (c s i j * a s l p * b s q r))) =
      A i j * B l p * C q r *
        ((∑ t : Fin m, u t i j * u t l p * u t q r) +
         (∑ s : Fin k,
           (a s i j * b s l p * c s q r +
            b s i j * c s l p * a s q r +
            c s i j * a s l p * b s q r))) := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hterm, hb i j l p q r]

/-- Elementary `3 × 3` matrix unit `E_{i, j}`. -/
private def E3 {K : Type*} [Field K] (i j : Fin 3) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun a b ↦ if a = i ∧ b = j then 1 else 0

private lemma E3_apply {K : Type*} [Field K] (i j a b : Fin 3) :
    E3 (K := K) i j a b = if a = i ∧ b = j then 1 else 0 := rfl

private lemma trace_mul_E3 {K : Type*} [Field K] (M : Matrix (Fin 3) (Fin 3) K) (i j : Fin 3) :
    (M * E3 j i).trace = M i j := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, E3_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp

private lemma eq_zero_of_trace_mul_eq_zero {K : Type*} [Field K]
    (M : Matrix (Fin 3) (Fin 3) K) (h : ∀ C, (M * C).trace = 0) : M = 0 := by
  ext i j
  have := h (E3 j i)
  rw [trace_mul_E3] at this
  exact this

private lemma exists_ne_zero_ker {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (f : V →ₗ[K] W) (hlt : Module.finrank K W < Module.finrank K V) :
    ∃ x : V, x ≠ 0 ∧ f x = 0 := by
  by_contra h
  push Not at h
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    by_contra hx0
    exact h x hx0 hx
  exact not_le.mpr hlt (LinearMap.finrank_le_finrank_of_injective hinj)

private lemma non_scalar_exists_noncollinear {K : Type*} [Field K]
    (X : Matrix (Fin 3) (Fin 3) K)
    (hns : ∀ c : K, X ≠ c • (1 : Matrix (Fin 3) (Fin 3) K)) :
    ∃ v : Fin 3 → K, ∀ c : K, X.mulVec v ≠ c • v := by
  by_contra h
  push Not at h
  have hbasis : ∀ j : Fin 3, ∃ c : K, X.mulVec (Pi.single j 1) = c • Pi.single j 1 :=
    fun j ↦ h (Pi.single j 1)
  choose d hd using hbasis
  have hdiag : ∀ i j : Fin 3, X i j = if i = j then d j else 0 := by
    intro i j
    have h1 := congr_fun (hd j) i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h1
    have hL : (∑ k : Fin 3, X i k * Pi.single (M := fun _ ↦ K) j (1 : K) k) = X i j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hL] at h1
    by_cases hij : i = j
    · subst hij; simp [h1]
    · simp [hij] at h1 ⊢; exact h1
  obtain ⟨c, hc⟩ := h (fun _ ↦ 1)
  have hdc : ∀ i : Fin 3, d i = c := by
    intro i
    have h1 := congr_fun hc i
    simp only [Matrix.mulVec, dotProduct, mul_one, Pi.smul_apply, smul_eq_mul] at h1
    have hL : (∑ k : Fin 3, X i k) = d i := by
      rw [Finset.sum_eq_single i]
      · simp [hdiag]
      · intro k _ hki; simp [hdiag, Ne.symm hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hL] at h1
    exact h1
  apply hns c
  ext i j
  rw [hdiag i j, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; simp [hdc]
  · simp [hij]

private lemma cross_ne_zero_of_noncollinear {K : Type*} [Field K]
    (v w : Fin 3 → K) (hv : v ≠ 0) (hnc : ∀ c : K, w ≠ c • v) :
    (v 1 * w 2 - v 2 * w 1 ≠ 0) ∨
    (v 2 * w 0 - v 0 * w 2 ≠ 0) ∨
    (v 0 * w 1 - v 1 * w 0 ≠ 0) := by
  by_contra h
  push Not at h
  rcases h with ⟨h0, h1, h2⟩
  have hvi : ∃ i : Fin 3, v i ≠ 0 := by
    by_contra h0'; push Not at h0'; exact hv (funext h0')
  obtain ⟨i, hi⟩ := hvi
  apply hnc (w i / v i)
  ext j
  simp only [Pi.smul_apply, smul_eq_mul]
  have hcross : v i * w j = v j * w i := by
    match i, j with
    | 0, 0 => ring
    | 0, 1 => exact sub_eq_zero.mp h2
    | 0, 2 => exact (sub_eq_zero.mp h1).symm
    | 1, 0 => exact (sub_eq_zero.mp h2).symm
    | 1, 1 => ring
    | 1, 2 => exact sub_eq_zero.mp h0
    | 2, 0 => exact sub_eq_zero.mp h1
    | 2, 1 => exact (sub_eq_zero.mp h0).symm
    | 2, 2 => ring
  rw [div_mul_eq_mul_div, eq_div_iff hi]
  linear_combination hcross

private def colMat {K : Type*} [Field K] (v0 v1 v2 : Fin 3 → K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j ↦ match j with
    | 0 => v0 i
    | 1 => v1 i
    | 2 => v2 i

private lemma colMat_mulVec_single0 {K : Type*} [Field K] (v0 v1 v2 : Fin 3 → K) :
    (colMat v0 v1 v2).mulVec (Pi.single 0 1) = v0 := by
  ext i; simp [colMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma colMat_mulVec_single1 {K : Type*} [Field K] (v0 v1 v2 : Fin 3 → K) :
    (colMat v0 v1 v2).mulVec (Pi.single 1 1) = v1 := by
  ext i; simp [colMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma colMat_mulVec_single2 {K : Type*} [Field K] (v0 v1 v2 : Fin 3 → K) :
    (colMat v0 v1 v2).mulVec (Pi.single 2 1) = v2 := by
  ext i; simp [colMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma colMat_det_expand {K : Type*} [Field K] (v0 v1 v2 : Fin 3 → K) :
    (colMat v0 v1 v2).det =
      v2 0 * (v0 1 * v1 2 - v0 2 * v1 1) +
      v2 1 * (v0 2 * v1 0 - v0 0 * v1 2) +
      v2 2 * (v0 0 * v1 1 - v0 1 * v1 0) := by
  rw [Matrix.det_fin_three]
  simp only [colMat, Matrix.of_apply]
  ring

private lemma block_upper_ad_four_indep {K : Type*} [Field K]
    (M : Matrix (Fin 3) (Fin 3) K)
    (h00 : M 0 0 = 0) (h10 : M 1 0 = 1) (h20 : M 2 0 = 0) (h21 : M 2 1 = 0) :
    ∃ Y : Fin 4 → Matrix (Fin 3) (Fin 3) K,
      ∀ c : Fin 4 → K, (∑ t : Fin 4, c t • (M * Y t - Y t * M)) = 0 → c = 0 := by
  refine ⟨fun t ↦ match t with
    | 0 => E3 0 0
    | 1 => E3 0 1
    | 2 => E3 0 2
    | 3 => E3 2 1, ?_⟩
  intro c hc
  have h00' := congr_fun (congr_fun hc 0) 0
  have h10' := congr_fun (congr_fun hc 1) 0
  have h12' := congr_fun (congr_fun hc 1) 2
  have h20' := congr_fun (congr_fun hc 2) 0
  simp [Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply,
    E3_apply, Fin.sum_univ_four, Fin.sum_univ_three, h00, h10, h20, h21] at h00' h10' h12' h20'
  ext t; fin_cases t
  · exact h10'
  · exact h00'
  · exact h12'
  · exact h20'

private lemma companion_ad_four_indep {K : Type*} [Field K]
    (M : Matrix (Fin 3) (Fin 3) K)
    (h00 : M 0 0 = 0) (h10 : M 1 0 = 1) (h20 : M 2 0 = 0)
    (h01 : M 0 1 = 0) (h11 : M 1 1 = 0) (h21 : M 2 1 = 1) :
    ∃ Y : Fin 4 → Matrix (Fin 3) (Fin 3) K,
      ∀ c : Fin 4 → K, (∑ t : Fin 4, c t • (M * Y t - Y t * M)) = 0 → c = 0 := by
  refine ⟨fun t ↦ match t with
    | 0 => E3 0 0
    | 1 => E3 0 1
    | 2 => E3 0 2
    | 3 => E3 1 2, ?_⟩
  intro c hc
  have h00' := congr_fun (congr_fun hc 0) 0
  have h01' := congr_fun (congr_fun hc 0) 1
  have h10' := congr_fun (congr_fun hc 1) 0
  have h11' := congr_fun (congr_fun hc 1) 1
  simp [Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply,
    E3_apply, Fin.sum_univ_four, Fin.sum_univ_three, h00, h10, h20, h01, h11, h21] at h00' h01' h10' h11'
  have hc1 : c 1 = 0 := h00'
  have hc2 : c 2 = 0 := h01'
  have hc0 : c 0 = 0 := h10'
  have hc3 : c 3 = 0 := by rw [hc1, zero_add, neg_eq_zero] at h11'; exact h11'
  ext t; fin_cases t
  · exact hc0
  · exact hc1
  · exact hc2
  · exact hc3

/-- **Core Adjoint-Rank Lower Bound (`rank(ad_X) ≥ 4`):**
Every non-scalar `3 × 3` matrix `X` over *any* field `K` admits four matrices whose
commutators with `X` are linearly independent over `K`. -/
theorem non_scalar_ad_four_indep {K : Type*} [Field K]
    (X : Matrix (Fin 3) (Fin 3) K)
    (hns : ∀ c : K, X ≠ c • (1 : Matrix (Fin 3) (Fin 3) K)) :
    ∃ B : Fin 4 → Matrix (Fin 3) (Fin 3) K,
      ∀ c : Fin 4 → K, (∑ t : Fin 4, c t • (X * B t - B t * X)) = 0 → c = 0 := by
  obtain ⟨v, hnc⟩ := non_scalar_exists_noncollinear X hns
  have hv : v ≠ 0 := by
    intro h0; subst h0; exact hnc 0 (by simp)
  set v1 : Fin 3 → K := X.mulVec v
  set v2 : Fin 3 → K := X.mulVec v1
  have hcross := cross_ne_zero_of_noncollinear v v1 hv hnc
  -- Helper: pull back 4 independent commutators along an invertible similarity `P`.
  have pullback : ∀ (P : Matrix (Fin 3) (Fin 3) K), P.det ≠ 0 →
      (∃ Y : Fin 4 → Matrix (Fin 3) (Fin 3) K,
        ∀ c : Fin 4 → K, (∑ t : Fin 4, c t • ((P⁻¹ * X * P) * Y t - Y t * (P⁻¹ * X * P))) = 0 →
          c = 0) →
      ∃ B : Fin 4 → Matrix (Fin 3) (Fin 3) K,
        ∀ c : Fin 4 → K, (∑ t : Fin 4, c t • (X * B t - B t * X)) = 0 → c = 0 := by
    intro P hP ⟨Y, hY⟩
    have hu : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
    have hPPi : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hu
    have hPiP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hu
    refine ⟨fun t ↦ P * Y t * P⁻¹, fun c hc ↦ hY c ?_⟩
    have hconj : ∀ t : Fin 4,
        (P⁻¹ * X * P) * Y t - Y t * (P⁻¹ * X * P) =
          P⁻¹ * (X * (P * Y t * P⁻¹) - (P * Y t * P⁻¹) * X) * P := by
      intro t
      rw [Matrix.mul_sub, Matrix.sub_mul]
      congr 1
      · simp only [Matrix.mul_assoc, hPiP, Matrix.mul_one]
      · simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc P⁻¹ P, hPiP, Matrix.one_mul]
    calc ∑ t : Fin 4, c t • ((P⁻¹ * X * P) * Y t - Y t * (P⁻¹ * X * P))
        = ∑ t : Fin 4, P⁻¹ * (c t • (X * (P * Y t * P⁻¹) - (P * Y t * P⁻¹) * X)) * P := by
          refine Finset.sum_congr rfl fun t _ ↦ by
            rw [hconj t, Matrix.mul_smul, Matrix.smul_mul]
      _ = P⁻¹ * (∑ t : Fin 4, c t • (X * (P * Y t * P⁻¹) - (P * Y t * P⁻¹) * X)) * P := by
          rw [Matrix.mul_sum, Matrix.sum_mul]
      _ = 0 := by rw [hc, Matrix.mul_zero, Matrix.zero_mul]
  by_cases hdep : ∃ a b : K, v2 = b • v + a • v1
  · -- Case 1: `X^2 v ∈ span(v, Xv)`; pick a standard basis vector `w` completing `{v, Xv}`.
    obtain ⟨a, b, hv2⟩ := hdep
    have hexw : ∃ w : Fin 3 → K, (colMat v v1 w).det ≠ 0 := by
      rcases hcross with h0 | h1 | h2
      · refine ⟨Pi.single 0 1, ?_⟩; rw [colMat_det_expand]; simpa using h0
      · refine ⟨Pi.single 1 1, ?_⟩; rw [colMat_det_expand]; simpa using h1
      · refine ⟨Pi.single 2 1, ?_⟩; rw [colMat_det_expand]; simpa using h2
    obtain ⟨w, hP⟩ := hexw
    set P := colMat v v1 w
    have hu : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
    have hPiP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hu
    set M := P⁻¹ * X * P
    have hcol0 : M.mulVec (Pi.single 0 1) = Pi.single 1 1 := by
      calc M.mulVec (Pi.single 0 1)
          = P⁻¹.mulVec (X.mulVec (P.mulVec (Pi.single 0 1))) := by
            simp only [M, ← Matrix.mulVec_mulVec]
        _ = P⁻¹.mulVec (P.mulVec (Pi.single 1 1)) := by
            rw [colMat_mulVec_single0, colMat_mulVec_single1]
        _ = Pi.single 1 1 := by rw [Matrix.mulVec_mulVec, hPiP, Matrix.one_mulVec]
    have hcol1 : M.mulVec (Pi.single 1 1) = b • Pi.single 0 1 + a • Pi.single 1 1 := by
      have hPv : P.mulVec (b • Pi.single 0 1 + a • Pi.single 1 1) = v2 := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
          colMat_mulVec_single0, colMat_mulVec_single1, hv2]
      calc M.mulVec (Pi.single 1 1)
          = P⁻¹.mulVec (X.mulVec (P.mulVec (Pi.single 1 1))) := by
            simp only [M, ← Matrix.mulVec_mulVec]
        _ = P⁻¹.mulVec (P.mulVec (b • Pi.single 0 1 + a • Pi.single 1 1)) := by
            rw [colMat_mulVec_single1, hPv]
        _ = b • Pi.single 0 1 + a • Pi.single 1 1 := by
            rw [Matrix.mulVec_mulVec, hPiP, Matrix.one_mulVec]
    have hM_single : ∀ i j : Fin 3, M.mulVec (Pi.single j 1) i = M i j := by
      intro i j
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have h00 : M 0 0 = 0 := by rw [← hM_single, hcol0]; simp
    have h10 : M 1 0 = 1 := by rw [← hM_single, hcol0]; simp
    have h20 : M 2 0 = 0 := by rw [← hM_single, hcol0]; simp
    have h21 : M 2 1 = 0 := by rw [← hM_single, hcol1]; simp
    exact pullback P hP (block_upper_ad_four_indep M h00 h10 h20 h21)
  · -- Case 2: `{v, Xv, X^2 v}` is linearly independent; `P = [v, Xv, X^2 v]` is invertible.
    set P := colMat v v1 v2
    have hP : P.det ≠ 0 := by
      intro hdet0
      have hPadj : P * P.adjugate = 0 := by
        rw [Matrix.mul_adjugate, hdet0, zero_smul]
      have hadj2 : P.adjugate 2 0 = v 1 * v1 2 - v 2 * v1 1 ∧
          P.adjugate 2 1 = v 2 * v1 0 - v 0 * v1 2 ∧
          P.adjugate 2 2 = v 0 * v1 1 - v 1 * v1 0 := by
        refine ⟨?_, ?_, ?_⟩ <;>
          simp [P, Matrix.adjugate_apply, Matrix.updateRow_apply, Matrix.det_fin_three, colMat] <;>
          ring
      have hexk : ∃ k : Fin 3, P.adjugate 2 k ≠ 0 := by
        rcases hcross with h0 | h1 | h2
        · exact ⟨0, by rw [hadj2.1]; exact h0⟩
        · exact ⟨1, by rw [hadj2.2.1]; exact h1⟩
        · exact ⟨2, by rw [hadj2.2.2]; exact h2⟩
      obtain ⟨k, hk⟩ := hexk
      set u0 := P.adjugate 0 k
      set u1 := P.adjugate 1 k
      set u2 := P.adjugate 2 k
      have hlin : u0 • v + u1 • v1 + u2 • v2 = 0 := by
        ext i
        have hi := congr_fun (congr_fun hPadj i) k
        simp only [Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_three] at hi
        have hp0 : P i 0 = v i := rfl
        have hp1 : P i 1 = v1 i := rfl
        have hp2 : P i 2 = v2 i := rfl
        rw [hp0, hp1, hp2] at hi
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        linear_combination hi
      apply hdep
      refine ⟨-(u1 / u2), -(u0 / u2), ?_⟩
      ext i
      have hi := congr_fun hlin i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
      have hu2 : u2 ≠ 0 := hk
      field_simp [hu2]
      linear_combination hi
    have hu : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
    have hPiP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hu
    set M := P⁻¹ * X * P
    have hcol0 : M.mulVec (Pi.single 0 1) = Pi.single 1 1 := by
      calc M.mulVec (Pi.single 0 1)
          = P⁻¹.mulVec (X.mulVec (P.mulVec (Pi.single 0 1))) := by
            simp only [M, ← Matrix.mulVec_mulVec]
        _ = P⁻¹.mulVec (P.mulVec (Pi.single 1 1)) := by
            rw [colMat_mulVec_single0, colMat_mulVec_single1]
        _ = Pi.single 1 1 := by rw [Matrix.mulVec_mulVec, hPiP, Matrix.one_mulVec]
    have hcol1 : M.mulVec (Pi.single 1 1) = Pi.single 2 1 := by
      calc M.mulVec (Pi.single 1 1)
          = P⁻¹.mulVec (X.mulVec (P.mulVec (Pi.single 1 1))) := by
            simp only [M, ← Matrix.mulVec_mulVec]
        _ = P⁻¹.mulVec (P.mulVec (Pi.single 2 1)) := by
            rw [colMat_mulVec_single1, colMat_mulVec_single2]
        _ = Pi.single 2 1 := by rw [Matrix.mulVec_mulVec, hPiP, Matrix.one_mulVec]
    have hM_single : ∀ i j : Fin 3, M.mulVec (Pi.single j 1) i = M i j := by
      intro i j
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have h00 : M 0 0 = 0 := by rw [← hM_single, hcol0]; simp
    have h10 : M 1 0 = 1 := by rw [← hM_single, hcol0]; simp
    have h20 : M 2 0 = 0 := by rw [← hM_single, hcol0]; simp
    have h01 : M 0 1 = 0 := by rw [← hM_single, hcol1]; simp
    have h11 : M 1 1 = 0 := by rw [← hM_single, hcol1]; simp
    have h21 : M 2 1 = 1 := by rw [← hM_single, hcol1]; simp
    exact pullback P hP (companion_ad_four_indep M h00 h10 h20 h01 h11 h21)

private def pairLin {K : Type*} [Field K] (Y : Matrix (Fin 3) (Fin 3) K) :
    Matrix (Fin 3) (Fin 3) K →ₗ[K] K where
  toFun A := pair Y A
  map_add' A B := by simp [pair, mul_add, Finset.sum_add_distrib]
  map_smul' c A := by
    simp only [pair, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma cartan_antisym {K : Type*} [Field K] {m k : ℕ}
    {u : Fin m → Matrix (Fin 3) (Fin 3) K}
    {a b c : Fin k → Matrix (Fin 3) (Fin 3) K}
    (h : IsC3DecompK m k u a b c) (A B C : Matrix (Fin 3) (Fin 3) K) :
    ((A * B - B * A) * C).trace =
      ∑ s : Fin k,
        ((pair (a s) A * pair (b s) B * pair (c s) C +
          pair (b s) A * pair (c s) B * pair (a s) C +
          pair (c s) A * pair (a s) B * pair (b s) C) -
         (pair (a s) B * pair (b s) A * pair (c s) C +
          pair (b s) B * pair (c s) A * pair (a s) C +
          pair (c s) B * pair (a s) A * pair (b s) C)) := by
  have h1 := h A B C
  have h2 := h B A C
  have hsub : ((A * B - B * A) * C).trace = (A * B * C).trace - (B * A * C).trace := by
    rw [sub_mul, Matrix.trace_sub]
  rw [hsub, h1, h2]
  have hfix : (∑ r : Fin m, pair (u r) A * pair (u r) B * pair (u r) C) =
      ∑ r : Fin m, pair (u r) B * pair (u r) A * pair (u r) C := by
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hfix, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]

/-- **Universal `char K ≠ 3` Cartan 3-Form Bound (Theorem 1 of the paper):**
Over *every* field `K` with `(3 : K) ≠ 0`, any `C_3`-invariant decomposition of `⟨3, 3, 3⟩`
into `m` fixed cubes and `k` free `C_3`-orbits satisfies `4 ≤ k` (and hence `12 ≤ m + 3 * k`). -/
theorem cartan_c3_k_ge_four {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) {m k : ℕ}
    {u : Fin m → Matrix (Fin 3) (Fin 3) K}
    {a b c : Fin k → Matrix (Fin 3) (Fin 3) K}
    (h : IsC3DecompK m k u a b c) :
    4 ≤ k := by
  by_contra hlt
  push Not at hlt
  -- Pack `trace` + up to 6 pairings from the first `min(k, 2)` orbits into `M_3(K) →ₗ[K] (Fin 7 → K)`.
  let getA : ℕ → Matrix (Fin 3) (Fin 3) K := fun n ↦ if hn : n < k then a ⟨n, hn⟩ else 0
  let getB : ℕ → Matrix (Fin 3) (Fin 3) K := fun n ↦ if hn : n < k then b ⟨n, hn⟩ else 0
  let getC : ℕ → Matrix (Fin 3) (Fin 3) K := fun n ↦ if hn : n < k then c ⟨n, hn⟩ else 0
  let φ : Matrix (Fin 3) (Fin 3) K →ₗ[K] (Fin 7 → K) :=
    LinearMap.pi fun idx ↦ match idx with
      | 0 => pairLin (getA 0)
      | 1 => pairLin (getB 0)
      | 2 => pairLin (getC 0)
      | 3 => pairLin (getA 1)
      | 4 => pairLin (getB 1)
      | 5 => pairLin (getC 1)
      | 6 => Matrix.traceLinearMap (Fin 3) K K
  have hdim : Module.finrank K (Fin 7 → K) < Module.finrank K (Matrix (Fin 3) (Fin 3) K) := by
    simp [Module.finrank_matrix]
  obtain ⟨X, hX0, hφX⟩ := exists_ne_zero_ker φ hdim
  have htrX : X.trace = 0 := congr_fun hφX 6
  have hnsX : ∀ s : K, X ≠ s • (1 : Matrix (Fin 3) (Fin 3) K) := by
    intro s hs
    have hts : X.trace = 3 * s := by
      rw [hs, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
      simp only [smul_eq_mul, Nat.cast_ofNat]
      ring
    rw [htrX] at hts
    have hs0 : s = 0 := (mul_eq_zero.mp hts.symm).resolve_left h3
    rw [hs0, zero_smul] at hs
    exact hX0 hs
  obtain ⟨B, hBindep⟩ := non_scalar_ad_four_indep X hnsX
  -- Pick `α : Fin 4 → K`, `α ≠ 0`, making `M := ∑ t, α t • B t` kill orbit 2 (if `2 < k`).
  let ψ : (Fin 4 → K) →ₗ[K] (Fin 3 → K) :=
    LinearMap.pi fun idx ↦
      { toFun := fun α ↦
          let M := ∑ t : Fin 4, α t • B t
          match idx with
          | 0 => pair (getA 2) M
          | 1 => pair (getB 2) M
          | 2 => pair (getC 2) M
        map_add' := fun α β ↦ by
          have hadd : (∑ t : Fin 4, (α + β) t • B t) =
              (∑ t : Fin 4, α t • B t) + (∑ t : Fin 4, β t • B t) := by
            simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
          fin_cases idx <;>
            simp only [hadd, pair, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun r α ↦ by
          have hsm : (∑ t : Fin 4, (r • α) t • B t) = r • (∑ t : Fin 4, α t • B t) := by
            simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
          fin_cases idx <;>
            simp only [hsm, RingHom.id_apply, pair, Matrix.smul_apply, smul_eq_mul,
              Finset.mul_sum] <;>
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring }
  have hdim2 : Module.finrank K (Fin 3 → K) < Module.finrank K (Fin 4 → K) := by
    simp
  obtain ⟨α, hα0, hψα⟩ := exists_ne_zero_ker ψ hdim2
  set M := ∑ t : Fin 4, α t • B t
  have hcomm0 : X * M - M * X = 0 := by
    apply eq_zero_of_trace_mul_eq_zero
    intro C
    rw [cartan_antisym h X M C]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    have hs : s.val = 0 ∨ s.val = 1 ∨ s.val = 2 := by omega
    rcases hs with hs0 | hs1 | hs2
    · have ha0 : pair (a s) X = 0 := by
        have heq : getA 0 = a s := by
          dsimp only [getA]; split_ifs with h0
          · exact congrArg a (Fin.ext hs0.symm)
          · omega
        simpa [φ, pairLin, heq] using congr_fun hφX 0
      have hb0 : pair (b s) X = 0 := by
        have heq : getB 0 = b s := by
          dsimp only [getB]; split_ifs with h0
          · exact congrArg b (Fin.ext hs0.symm)
          · omega
        simpa [φ, pairLin, heq] using congr_fun hφX 1
      have hc0 : pair (c s) X = 0 := by
        have heq : getC 0 = c s := by
          dsimp only [getC]; split_ifs with h0
          · exact congrArg c (Fin.ext hs0.symm)
          · omega
        simpa [φ, pairLin, heq] using congr_fun hφX 2
      rw [ha0, hb0, hc0]; ring
    · have ha1 : pair (a s) X = 0 := by
        have heq : getA 1 = a s := by
          dsimp only [getA]; split_ifs with h1
          · exact congrArg a (Fin.ext hs1.symm)
          · omega
        simpa [φ, pairLin, heq] using congr_fun hφX 3
      have hb1 : pair (b s) X = 0 := by
        have heq : getB 1 = b s := by
          dsimp only [getB]; split_ifs with h1
          · exact congrArg b (Fin.ext hs1.symm)
          · omega
        simpa [φ, pairLin, heq] using congr_fun hφX 4
      have hc1 : pair (c s) X = 0 := by
        have heq : getC 1 = c s := by
          dsimp only [getC]; split_ifs with h1
          · exact congrArg c (Fin.ext hs1.symm)
          · omega
        simpa [φ, pairLin, heq] using congr_fun hφX 5
      rw [ha1, hb1, hc1]; ring
    · have ha2 : pair (a s) M = 0 := by
        have heq : getA 2 = a s := by
          dsimp only [getA]; split_ifs with h2
          · exact congrArg a (Fin.ext hs2.symm)
          · omega
        simpa [ψ, M, heq] using congr_fun hψα 0
      have hb2 : pair (b s) M = 0 := by
        have heq : getB 2 = b s := by
          dsimp only [getB]; split_ifs with h2
          · exact congrArg b (Fin.ext hs2.symm)
          · omega
        simpa [ψ, M, heq] using congr_fun hψα 1
      have hc2 : pair (c s) M = 0 := by
        have heq : getC 2 = c s := by
          dsimp only [getC]; split_ifs with h2
          · exact congrArg c (Fin.ext hs2.symm)
          · omega
        simpa [ψ, M, heq] using congr_fun hψα 2
      rw [ha2, hb2, hc2]; ring
  have hsum : (∑ t : Fin 4, α t • (X * B t - B t * X)) = 0 := by
    calc ∑ t : Fin 4, α t • (X * B t - B t * X)
        = ∑ t : Fin 4, (X * (α t • B t) - (α t • B t) * X) := by
          refine Finset.sum_congr rfl fun t _ ↦ by
            rw [smul_sub, Matrix.mul_smul, Matrix.smul_mul]
      _ = X * M - M * X := by
          rw [Finset.sum_sub_distrib, ← Matrix.mul_sum, ← Matrix.sum_mul]
      _ = 0 := hcomm0
  exact hα0 (hBindep α hsum)

/-- Direct corollary from the 729 trace-convention Brent equations over any field `K` with `3 ≠ 0`:
`4 ≤ k` and `12 ≤ m + 3 * k`. -/
theorem cartan_c3_brentTrace_rank_ge_twelve {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) {m k : ℕ}
    {u : Fin m → Matrix (Fin 3) (Fin 3) K}
    {a b c : Fin k → Matrix (Fin 3) (Fin 3) K}
    (hb : IsC3BrentTraceK m k u a b c) :
    4 ≤ k ∧ 12 ≤ m + 3 * k := by
  have hk := cartan_c3_k_ge_four h3 (isC3DecompK_of_brentTraceK hb)
  exact ⟨hk, by omega⟩

end UniversalCartan

/-! ## Part 2: Kernel-Checked `K × C_3`-Invariant Rank-25 Scheme over `ℤ[1/2]` (Proposition 1 of the paper) -/

section KxC3Witness

private def kxc3UArr : Array (Array Int) := #[
  #[0, 0, 0, 0, 0, 0, 0, 1, 1],
  #[0, 0, 0, 0, 0, 0, 0, 1, -1],
  #[0, 0, 0, 1, 0, 0, 1, 0, 0],
  #[0, 0, 0, 1, 0, 0, -1, 0, 0],
  #[0, 1, -1, 0, 0, 0, 0, 0, 0],
  #[0, 1, 1, 0, 0, 0, 0, 0, 0],
  #[1, 0, 0, 0, 1, 0, 0, 0, 1],
  #[2, -4, 0, -1, 2, 0, 0, 0, 2],
  #[2, 4, 0, 1, 2, 0, 0, 0, 2],
  #[0, 0, 0, 1, 2, 0, 0, 0, 2],
  #[0, 0, 0, 1, -2, 0, 0, 0, -2],
  #[2, 0, 0, 1, 0, 0, 0, 0, 0],
  #[2, 0, 0, -1, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 1, 0, 0, 2],
  #[0, 0, 0, 0, 0, 1, 0, 0, -2],
  #[0, 0, 0, 0, 2, -1, 0, -4, 2],
  #[0, 0, 0, 0, 2, 1, 0, 4, 2],
  #[0, 0, 0, 0, 2, 1, 0, 0, 0],
  #[0, 0, 0, 0, 2, -1, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 1, 0, 0],
  #[1, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 1, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 1, 0, 0],
  #[0, 1, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 1, 0, 1, 0]
]

private def kxc3VArr : Array (Array Int) := #[
  #[0, 0, 0, 1, 0, 0, 1, 0, 0],
  #[0, 0, 0, 1, 0, 0, -1, 0, 0],
  #[0, 1, -1, 0, 0, 0, 0, 0, 0],
  #[0, 1, 1, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 1, 1],
  #[0, 0, 0, 0, 0, 0, 0, 1, -1],
  #[1, 0, 0, 0, 1, 0, 0, 0, 1],
  #[0, 0, 0, 1, 2, 0, 0, 0, 2],
  #[0, 0, 0, 1, -2, 0, 0, 0, -2],
  #[2, 0, 0, 1, 0, 0, 0, 0, 0],
  #[2, 0, 0, -1, 0, 0, 0, 0, 0],
  #[2, -4, 0, -1, 2, 0, 0, 0, 2],
  #[2, 4, 0, 1, 2, 0, 0, 0, 2],
  #[0, 0, 0, 0, 2, -1, 0, -4, 2],
  #[0, 0, 0, 0, 2, 1, 0, 4, 2],
  #[0, 0, 0, 0, 2, 1, 0, 0, 0],
  #[0, 0, 0, 0, 2, -1, 0, 0, 0],
  #[0, 0, 0, 0, 0, 1, 0, 0, 2],
  #[0, 0, 0, 0, 0, 1, 0, 0, -2],
  #[1, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 1, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 1, 0, 0],
  #[0, 1, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 1, 0, 1, 0],
  #[0, 0, 0, 0, 0, 0, 1, 0, 0]
]

private def kxc3W16Arr : Array (Array Int) := #[
  #[0, -8, 8, 0, 0, 0, 0, 0, 0],
  #[0, 8, 8, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, -8, -8],
  #[0, 0, 0, 0, 0, 0, 0, 8, -8],
  #[0, 0, 0, -8, 0, 0, -8, 0, 0],
  #[0, 0, 0, 8, 0, 0, -8, 0, 0],
  #[16, 0, 0, 0, 16, 0, 0, 0, 16],
  #[-2, 0, 0, -1, 0, 0, 0, 0, 0],
  #[2, 0, 0, -1, 0, 0, 0, 0, 0],
  #[-2, 4, 0, 1, -2, 0, 0, 0, -2],
  #[2, 4, 0, 1, 2, 0, 0, 0, 2],
  #[0, 0, 0, -1, -2, 0, 0, 0, -2],
  #[0, 0, 0, 1, -2, 0, 0, 0, -2],
  #[0, 0, 0, 0, -2, -1, 0, 0, 0],
  #[0, 0, 0, 0, 2, -1, 0, 0, 0],
  #[0, 0, 0, 0, 0, -1, 0, 0, -2],
  #[0, 0, 0, 0, 0, 1, 0, 0, -2],
  #[0, 0, 0, 0, -2, 1, 0, 4, -2],
  #[0, 0, 0, 0, 2, 1, 0, 4, 2],
  #[0, 0, 16, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 16, 0, 0],
  #[16, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 16, 0, 16, 0],
  #[0, 0, 0, 0, 0, 0, 16, 0, 0],
  #[0, 16, 0, 0, 0, 0, 0, 0, 0]
]

/-- Exact `(target_term, 16*α, 16*β, 16*γ)` table for all 12 elements `(s, c) ∈ K × C_3`
and all 25 terms of `KxC3_r25_Zhalf_Q.json`. -/
private def kxc3ActionArr : Array (Array (Nat × Int × Int × Int)) := #[
  #[(0, 16, 16, 16), (1, 16, 16, 16), (2, 16, 16, 16), (3, 16, 16, 16), (4, 16, 16, 16), (5, 16, 16, 16), (6, 16, 16, 16), (7, 16, 16, 16), (8, 16, 16, 16), (9, 16, 16, 16), (10, 16, 16, 16), (11, 16, 16, 16), (12, 16, 16, 16), (13, 16, 16, 16), (14, 16, 16, 16), (15, 16, 16, 16), (16, 16, 16, 16), (17, 16, 16, 16), (18, 16, 16, 16), (19, 16, 16, 16), (20, 16, 16, 16), (21, 16, 16, 16), (22, 16, 16, 16), (23, 16, 16, 16), (24, 16, 16, 16)],
  #[(4, -128, 16, -2), (5, 128, 16, 2), (0, -128, 16, -2), (1, 128, 16, 2), (2, -128, 16, -2), (3, 128, 16, 2), (6, 256, 16, 1), (11, -16, 16, -16), (12, 16, 16, 16), (7, -16, 16, -16), (8, 16, 16, 16), (9, -16, 16, -16), (10, 16, 16, 16), (17, -16, 16, -16), (18, 16, 16, 16), (13, -16, 16, -16), (14, 16, 16, 16), (15, -16, 16, -16), (16, 16, 16, 16), (21, 256, 16, 1), (19, 256, 16, 1), (20, 256, 16, 1), (24, 256, 16, 1), (22, 256, 16, 1), (23, 256, 16, 1)],
  #[(2, 16, -128, -2), (3, 16, 128, 2), (4, 16, -128, -2), (5, 16, 128, 2), (0, 16, -128, -2), (1, 16, 128, 2), (6, 16, 256, 1), (9, 16, -16, -16), (10, 16, 16, 16), (11, 16, -16, -16), (12, 16, 16, 16), (7, 16, -16, -16), (8, 16, 16, 16), (15, 16, -16, -16), (16, 16, 16, 16), (17, 16, -16, -16), (18, 16, 16, 16), (13, 16, -16, -16), (14, 16, 16, 16), (20, 16, 256, 1), (21, 16, 256, 1), (19, 16, 256, 1), (23, 16, 256, 1), (24, 16, 256, 1), (22, 16, 256, 1)],
  #[(0, 16, -16, -16), (1, 16, -16, -16), (2, -16, -16, 16), (3, -16, -16, 16), (4, -16, 16, -16), (5, -16, 16, -16), (6, 16, 16, 16), (8, 16, -16, -16), (7, 16, -16, -16), (10, -16, 16, -16), (9, -16, 16, -16), (12, 16, 16, 16), (11, 16, 16, 16), (13, 16, 16, 16), (14, 16, 16, 16), (15, 16, 16, 16), (16, 16, 16, 16), (17, 16, 16, 16), (18, 16, 16, 16), (19, -16, 16, -16), (20, 16, -16, -16), (21, -16, -16, 16), (22, -16, -16, 16), (23, -16, 16, -16), (24, 16, -16, -16)],
  #[(4, 128, 16, 2), (5, -128, 16, -2), (0, -128, -16, 2), (1, 128, -16, -2), (2, 128, -16, -2), (3, -128, -16, 2), (6, 256, 16, 1), (12, -16, 16, -16), (11, 16, 16, 16), (8, -16, -16, 16), (7, 16, -16, -16), (10, 16, 16, 16), (9, -16, 16, -16), (17, -16, 16, -16), (18, 16, 16, 16), (13, -16, 16, -16), (14, 16, 16, 16), (15, -16, 16, -16), (16, 16, 16, 16), (21, -256, -16, 1), (19, -256, 16, -1), (20, 256, -16, -1), (24, 256, -16, -1), (22, -256, -16, 1), (23, -256, 16, -1)],
  #[(2, -16, 128, -2), (3, -16, -128, 2), (4, -16, -128, 2), (5, -16, 128, -2), (0, 16, 128, 2), (1, 16, -128, -2), (6, 16, 256, 1), (10, -16, -16, 16), (9, -16, 16, -16), (12, 16, -16, -16), (11, 16, 16, 16), (8, 16, 16, 16), (7, 16, -16, -16), (15, 16, -16, -16), (16, 16, 16, 16), (17, 16, -16, -16), (18, 16, 16, 16), (13, 16, -16, -16), (14, 16, 16, 16), (20, 16, -256, -1), (21, -16, -256, 1), (19, -16, 256, -1), (23, -16, 256, -1), (24, 16, -256, -1), (22, -16, -256, 1)],
  #[(1, -16, -16, 16), (0, -16, -16, 16), (3, -16, -16, 16), (2, -16, -16, 16), (5, -16, -16, 16), (4, -16, -16, 16), (6, 16, 16, 16), (8, 16, -16, -16), (7, 16, -16, -16), (10, -16, 16, -16), (9, -16, 16, -16), (12, 16, 16, 16), (11, 16, 16, 16), (14, -16, 16, -16), (13, -16, 16, -16), (16, 16, 16, 16), (15, 16, 16, 16), (18, 16, -16, -16), (17, 16, -16, -16), (19, 16, 16, 16), (20, 16, 16, 16), (21, 16, 16, 16), (22, 16, -16, -16), (23, -16, -16, 16), (24, -16, 16, -16)],
  #[(5, 128, -16, -2), (4, -128, -16, 2), (1, 128, -16, -2), (0, -128, -16, 2), (3, 128, -16, -2), (2, -128, -16, 2), (6, 256, 16, 1), (12, -16, 16, -16), (11, 16, 16, 16), (8, -16, -16, 16), (7, 16, -16, -16), (10, 16, 16, 16), (9, -16, 16, -16), (18, -16, -16, 16), (17, 16, -16, -16), (14, 16, 16, 16), (13, -16, 16, -16), (16, -16, 16, -16), (15, 16, 16, 16), (21, 256, 16, 1), (19, 256, 16, 1), (20, 256, 16, 1), (24, -256, 16, -1), (22, 256, -16, -1), (23, -256, -16, 1)],
  #[(3, -16, 128, -2), (2, -16, -128, 2), (5, -16, 128, -2), (4, -16, -128, 2), (1, -16, 128, -2), (0, -16, -128, 2), (6, 16, 256, 1), (10, -16, -16, 16), (9, -16, 16, -16), (12, 16, -16, -16), (11, 16, 16, 16), (8, 16, 16, 16), (7, 16, -16, -16), (16, 16, -16, -16), (15, 16, 16, 16), (18, 16, 16, 16), (17, 16, -16, -16), (14, -16, -16, 16), (13, -16, 16, -16), (20, 16, 256, 1), (21, 16, 256, 1), (19, 16, 256, 1), (23, -16, -256, 1), (24, -16, 256, -1), (22, 16, -256, -1)],
  #[(1, -16, 16, -16), (0, -16, 16, -16), (3, 16, 16, 16), (2, 16, 16, 16), (5, 16, -16, -16), (4, 16, -16, -16), (6, 16, 16, 16), (7, 16, 16, 16), (8, 16, 16, 16), (9, 16, 16, 16), (10, 16, 16, 16), (11, 16, 16, 16), (12, 16, 16, 16), (14, -16, 16, -16), (13, -16, 16, -16), (16, 16, 16, 16), (15, 16, 16, 16), (18, 16, -16, -16), (17, 16, -16, -16), (19, -16, 16, -16), (20, 16, -16, -16), (21, -16, -16, 16), (22, -16, 16, -16), (23, 16, -16, -16), (24, -16, -16, 16)],
  #[(5, -128, -16, 2), (4, 128, -16, -2), (1, 128, 16, 2), (0, -128, 16, -2), (3, -128, 16, -2), (2, 128, 16, 2), (6, 256, 16, 1), (11, -16, 16, -16), (12, 16, 16, 16), (7, -16, 16, -16), (8, 16, 16, 16), (9, -16, 16, -16), (10, 16, 16, 16), (18, -16, -16, 16), (17, 16, -16, -16), (14, 16, 16, 16), (13, -16, 16, -16), (16, -16, 16, -16), (15, 16, 16, 16), (21, -256, -16, 1), (19, -256, 16, -1), (20, 256, -16, -1), (24, -256, -16, 1), (22, -256, 16, -1), (23, 256, -16, -1)],
  #[(3, 16, -128, -2), (2, 16, 128, 2), (5, 16, 128, 2), (4, 16, -128, -2), (1, -16, -128, 2), (0, -16, 128, -2), (6, 16, 256, 1), (9, 16, -16, -16), (10, 16, 16, 16), (11, 16, -16, -16), (12, 16, 16, 16), (7, 16, -16, -16), (8, 16, 16, 16), (16, 16, -16, -16), (15, 16, 16, 16), (18, 16, 16, 16), (17, 16, -16, -16), (14, -16, -16, 16), (13, -16, 16, -16), (20, 16, -256, -1), (21, -16, -256, 1), (19, -16, 256, -1), (23, 16, -256, -1), (24, -16, -256, 1), (22, -16, 256, -1)]
]

def kxc3U (r : Fin 25) (i j : Fin 3) : Int :=
  (kxc3UArr.getD r.val #[]).getD (3 * i.val + j.val) 0

def kxc3V (r : Fin 25) (i j : Fin 3) : Int :=
  (kxc3VArr.getD r.val #[]).getD (3 * i.val + j.val) 0

def kxc3W16 (r : Fin 25) (i j : Fin 3) : Int :=
  (kxc3W16Arr.getD r.val #[]).getD (3 * i.val + j.val) 0

/-- Diagonal sign action of the Klein 4-group `K = {diag(±1, ±1, 1)}` on `Fin 3`. -/
def kSign (s : Fin 4) (i : Fin 3) : Int :=
  match s.val, i.val with
  | 1, 0 => -1
  | 2, 1 => -1
  | 3, 2 => -1
  | _, _ => 1

/-- Conjugation action of `s ∈ K` on a `3 × 3` matrix entry `(i, j)`. -/
def kConj (s : Fin 4) (i j : Fin 3) : Int :=
  kSign s i * kSign s j

/-- Target index of `r : Fin 25` under `(s, c) ∈ K × C_3`. -/
def kxc3Perm (s : Fin 4) (c : Fin 3) (r : Fin 25) : Fin 25 :=
  ⟨((kxc3ActionArr.getD (3 * s.val + c.val) #[]).getD r.val (0, 0, 0, 0)).1 % 25,
    Nat.mod_lt _ (by decide)⟩

/-- Action of `(s, c) ∈ K × C_3` on the 3 factors `(u, v, w)` of term `r` (trace convention). -/
def kxc3ActU (s : Fin 4) (c : Fin 3) (r : Fin 25) (i j : Fin 3) : Int :=
  kConj s i j * match c.val with
    | 0 => kxc3U r i j
    | 1 => kxc3W16 r i j
    | _ => kxc3V r i j

def kxc3ActV (s : Fin 4) (c : Fin 3) (r : Fin 25) (i j : Fin 3) : Int :=
  kConj s i j * match c.val with
    | 0 => kxc3V r i j
    | 1 => kxc3U r i j
    | _ => kxc3W16 r i j

def kxc3ActW (s : Fin 4) (c : Fin 3) (r : Fin 25) (i j : Fin 3) : Int :=
  kConj s i j * match c.val with
    | 0 => kxc3W16 r i j
    | 1 => kxc3V r i j
    | _ => kxc3U r i j

/-- All 729 scaled Brent equations `∑_{r=0}^{24} U_r V_r (16 W_r) = 16 · ⟨3,3,3⟩` over `ℤ`,
verified directly in the Lean 4 kernel (`decide +kernel`). -/
theorem kxc3_brent_16_int :
    ∀ i j k l a b : Fin 3,
      (∑ r : Fin 25, kxc3U r i j * kxc3V r k l * kxc3W16 r a b) =
        if j = k ∧ l = a ∧ b = i then 16 else 0 := by
  decide +kernel

/-- Transfer to every commutative ring `R` in which `(2 : R)` is invertible (including `ℚ`,
`ℝ`, `ℂ`, `ℤ[1/2]`, and every `ZMod p` for odd prime `p`): `R_R^{K × C_3}(⟨3,3,3⟩) ≤ 25`. -/
theorem kxc3_brent_commRing {R : Type*} [CommRing R] (h2 : IsUnit (2 : R)) :
    ∃ inv16 : R, (16 : R) * inv16 = 1 ∧
      ∀ i j k l a b : Fin 3,
        (∑ r : Fin 25,
          (kxc3U r i j : R) * (kxc3V r k l : R) * ((kxc3W16 r a b : R) * inv16)) =
          if j = k ∧ l = a ∧ b = i then 1 else 0 := by
  obtain ⟨u, hu⟩ := h2
  refine ⟨(u⁻¹ : Rˣ) ^ 4, ?_, ?_⟩
  · have h16 : (16 : R) = ((u : R) ^ 4) := by
      rw [hu]; norm_num
    rw [h16, ← mul_pow, Units.mul_inv, one_pow]
  · intro i j k l a b
    have h16 : (16 : R) * ((u⁻¹ : Rˣ) : R) ^ 4 = 1 := by
      have h16' : (16 : R) = ((u : R) ^ 4) := by rw [hu]; norm_num
      rw [h16', ← mul_pow, Units.mul_inv, one_pow]
    have hint := congr_arg (Int.cast (R := R)) (kxc3_brent_16_int i j k l a b)
    push_cast at hint
    have hsum : (∑ r : Fin 25,
        (kxc3U r i j : R) * (kxc3V r k l : R) * ((kxc3W16 r a b : R) * ((u⁻¹ : Rˣ) : R) ^ 4)) =
        (∑ r : Fin 25, (kxc3U r i j : R) * (kxc3V r k l : R) * (kxc3W16 r a b : R)) *
          ((u⁻¹ : Rˣ) : R) ^ 4 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hsum, hint]
    split_ifs <;> simp [h16]

/-- Every element `(s, c) ∈ K × C_3` acts as a bijection on `Fin 25` (`decide +kernel`). -/
theorem kxc3_perm_bijective (s : Fin 4) (c : Fin 3) :
    Function.Bijective (kxc3Perm s c) := by
  have hinj : ∀ s : Fin 4, ∀ c : Fin 3, ∀ r1 r2 : Fin 25,
      kxc3Perm s c r1 = kxc3Perm s c r2 → r1 = r2 := by decide +kernel
  exact Finite.injective_iff_bijective.mp (hinj s c)

private theorem kxc3_action_scale_check :
    ∀ s : Fin 4, ∀ c : Fin 3, ∀ r : Fin 25,
      let e := (kxc3ActionArr.getD (3 * s.val + c.val) #[]).getD r.val (0, 0, 0, 0)
      let rp := kxc3Perm s c r
      let n1 := e.2.1
      let n2 := e.2.2.1
      let n3 := e.2.2.2
      n1 * n2 * n3 = 4096 ∧
      (∀ i j : Fin 3, 16 * kxc3ActU s c r i j = n1 * kxc3U rp i j) ∧
      (∀ k l : Fin 3, 16 * kxc3ActV s c r k l = n2 * kxc3V rp k l) ∧
      (∀ a b : Fin 3, 16 * kxc3ActW s c r a b = n3 * kxc3W16 rp a b) := by
  decide +kernel

/-- Exact 12-element `K × C_3` invariance of all 25 rank-1 tensors over `ℤ` (and hence over
every commutative ring `R` in which `2` is invertible). -/
theorem kxc3_invariant_12 (s : Fin 4) (c : Fin 3) (r : Fin 25)
    (i j k l a b : Fin 3) :
    kxc3ActU s c r i j * kxc3ActV s c r k l * kxc3ActW s c r a b =
      kxc3U (kxc3Perm s c r) i j * kxc3V (kxc3Perm s c r) k l *
        kxc3W16 (kxc3Perm s c r) a b := by
  obtain ⟨hprod, hu, hv, hw⟩ := kxc3_action_scale_check s c r
  have hmul :
      (4096 : Int) * (kxc3ActU s c r i j * kxc3ActV s c r k l * kxc3ActW s c r a b) =
      (4096 : Int) * (kxc3U (kxc3Perm s c r) i j * kxc3V (kxc3Perm s c r) k l *
        kxc3W16 (kxc3Perm s c r) a b) := by
    calc (4096 : Int) * (kxc3ActU s c r i j * kxc3ActV s c r k l * kxc3ActW s c r a b)
        = (16 * kxc3ActU s c r i j) * (16 * kxc3ActV s c r k l) * (16 * kxc3ActW s c r a b) := by
          ring
      _ = _ := by
          rw [hu i j, hv k l, hw a b]
          set e := (kxc3ActionArr.getD (3 * s.val + c.val) #[]).getD r.val (0, 0, 0, 0)
          calc (e.2.1 * kxc3U (kxc3Perm s c r) i j) *
                (e.2.2.1 * kxc3V (kxc3Perm s c r) k l) *
                (e.2.2.2 * kxc3W16 (kxc3Perm s c r) a b)
              = (e.2.1 * e.2.2.1 * e.2.2.2) *
                (kxc3U (kxc3Perm s c r) i j * kxc3V (kxc3Perm s c r) k l *
                  kxc3W16 (kxc3Perm s c r) a b) := by ring
            _ = _ := by rw [hprod]
  exact mul_left_cancel₀ (by decide : (4096 : Int) ≠ 0) hmul

end KxC3Witness

/-! ## Part 3: Kernel-Checked Rank-8 `ℤ` Witness for Smirnov's Leading Tangent Error `E_1` -/

section SmirnovE1Witness

private def e1UArr : Array (Array Int) := #[
  #[0, 0, 1, 0, 0, 0, 0, 0, 0],
  #[0, 0, 1, 0, 0, 0, 0, 0, 0],
  #[0, 1, 0, 0, 0, 0, 0, 0, 0],
  #[0, 1, 1, 0, 0, 0, 0, 0, 0],
  #[1, 0, 0, 0, 0, 0, 0, 0, 0],
  #[1, 0, -1, 0, 0, 0, 0, 0, 0],
  #[1, 1, 0, 0, 0, 0, 0, 0, 0],
  #[0, 1, 0, 0, 0, 0, 0, 0, 0]
]

private def e1VArr : Array (Array Int) := #[
  #[1, 1, 0, 0, 0, 0, -1, 0, 0],
  #[-2, -1, 0, 0, 0, 0, 1, 0, -1],
  #[0, 0, 0, 1, 0, 0, 1, 0, 0],
  #[0, 0, 0, 0, 0, 0, 1, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 1, 0],
  #[1, 1, 0, 0, 0, 0, 0, -1, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 1],
  #[0, 0, 0, 0, 0, 1, 0, 0, 0]
]

private def e1WArr : Array (Array Int) := #[
  #[-1, 0, 0, -1, 0, 0, 0, 0, 0],
  #[0, 0, 0, -1, 0, 0, 0, 0, 0],
  #[0, 1, -1, 0, 0, 0, 0, 0, 0],
  #[-1, -1, 0, 0, 0, 0, 0, 0, 0],
  #[-1, 0, 0, 0, 0, 1, 0, 0, 0],
  #[-1, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 1],
  #[0, 0, 0, 0, 0, 0, 0, 1, 0]
]

def e1U (r : Fin 8) (i : Fin 9) : Int := (e1UArr.getD r.val #[]).getD i.val 0
def e1V (r : Fin 8) (j : Fin 9) : Int := (e1VArr.getD r.val #[]).getD j.val 0
def e1W (r : Fin 8) (k : Fin 9) : Int := (e1WArr.getD r.val #[]).getD k.val 0

/-- Exact 14-entry `ε^1` leading tangent error tensor `E_1` of Smirnov's border-rank-20
degeneration of `⟨3, 3, 3⟩`. -/
def smirnovE1 (i j k : Fin 9) : Int :=
  match i.val, j.val, k.val with
  | 0, 0, 0 => -1
  | 0, 1, 0 => -1
  | 0, 7, 5 => 1
  | 0, 8, 8 => 1
  | 1, 3, 1 => 1
  | 1, 3, 2 => -1
  | 1, 5, 7 => 1
  | 1, 6, 0 => -1
  | 1, 6, 2 => -1
  | 1, 8, 8 => 1
  | 2, 0, 3 => 1
  | 2, 6, 1 => -1
  | 2, 7, 0 => -1
  | 2, 8, 3 => 1
  | _, _, _ => 0

/-- All 729 entries of `E_1` match the 8-term integer witness over `ℤ` (`decide +kernel`). -/
theorem smirnovE1_rank8_int :
    ∀ i j k : Fin 9, (∑ r : Fin 8, e1U r i * e1V r j * e1W r k) = smirnovE1 i j k := by
  decide +kernel

/-- All witness entries lie in `{-2, -1, 0, 1}` (`decide +kernel`). -/
theorem smirnovE1_entries_bounded :
    ∀ r : Fin 8, ∀ i : Fin 9,
      (-2 ≤ e1U r i ∧ e1U r i ≤ 1) ∧
      (-2 ≤ e1V r i ∧ e1V r i ≤ 1) ∧
      (-2 ≤ e1W r i ∧ e1W r i ≤ 1) := by
  decide +kernel

/-- Universal ring transfer: `R_R(E_1) ≤ 8` over every commutative ring `R`. -/
theorem smirnovE1_rank8_commRing {R : Type*} [CommRing R] :
    ∀ i j k : Fin 9,
      (∑ r : Fin 8, (e1U r i : R) * (e1V r j : R) * (e1W r k : R)) = (smirnovE1 i j k : R) := by
  intro i j k
  have h := congr_arg (Int.cast (R := R)) (smirnovE1_rank8_int i j k)
  simpa using h

end SmirnovE1Witness

end MM333Round4Theorems

#print axioms MM333Round4Theorems.isC3DecompK_of_brentTraceK
#print axioms MM333Round4Theorems.non_scalar_ad_four_indep
#print axioms MM333Round4Theorems.cartan_c3_k_ge_four
#print axioms MM333Round4Theorems.cartan_c3_brentTrace_rank_ge_twelve
#print axioms MM333Round4Theorems.kxc3_brent_16_int
#print axioms MM333Round4Theorems.kxc3_brent_commRing
#print axioms MM333Round4Theorems.kxc3_perm_bijective
#print axioms MM333Round4Theorems.kxc3_invariant_12
#print axioms MM333Round4Theorems.smirnovE1_rank8_int
#print axioms MM333Round4Theorems.smirnovE1_entries_bounded
#print axioms MM333Round4Theorems.smirnovE1_rank8_commRing
