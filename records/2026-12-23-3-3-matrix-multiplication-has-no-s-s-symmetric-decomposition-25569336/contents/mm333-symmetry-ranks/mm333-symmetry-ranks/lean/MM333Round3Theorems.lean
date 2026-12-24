import Mathlib

/-!
# Formalizations for 3 × 3 Matrix Multiplication

Standalone Lean 4.37 (Mathlib) kernel-checked formalization of two general theorems:

1. **Complete Theorem 1 over `ZMod 3` (Frobenius + Cartan 3-Form ⇒ `13 ≤ m + 3 * k`)**:
   For *every* `C_3`-invariant bilinear decomposition of `⟨3, 3, 3⟩` over `ZMod 3` into
   `m` fixed cubes `u_r^{\otimes 3}` and `k` free `C_3`-orbits `(a_s, b_s, c_s)`:
   * `char3_c3_fixed_count_ge_one`: `1 ≤ m` (Frobenius / diagonal `E_{00}` evaluation kills
     free `C_3`-orbits since `3 = 0` in `ZMod 3`);
   * `char3_c3_cartan_k_ge_four`: `4 ≤ k` (antisymmetrizing yields the Cartan 3-form
     `ω_3(A, B, C) = Tr([A, B] C)`; on the 7-dimensional complement `W ⊂ sl_3(𝔽_3)` of
     `⟨I_3⟩`, every nonzero `X ∈ W` admits one of 7 explicit `4 × 4` Pfaffian minors of
     `ι_X(ω_3|_W)` with nonzero determinant, contradicting rank `≤ 3` when `k ≤ 3` via
     finite pigeonhole);
   * `char3_c3_rank_ge_thirteen`: `13 ≤ m + 3 * k` (both directly from the trilinear trace
     identity and from `BrentTrace` on the `m + 3 * k` terms).

2. **Generalized `(a, r, r)` Minimal-Rank Slice Theorem (auxiliary; not used in the paper)**:
   For any `[Field K]`, `a r : ℕ`, and tensor slices `A : Fin a → Matrix (Fin r) (Fin r) K`
   admitting a rank-`r` decomposition `A i x y = ∑ t, u t i * v t x * w t y`:
   * `slice_commute_of_rank_eq`: if `S = ∑ i, α i • A i` is invertible (`IsUnit S.det`),
     then `M i := S⁻¹ * A i` pairwise commute (`M i * M j = M j * M i`);
   * `slice_frob_of_rank_eq_zmod`: over `ZMod p` (`[Fact p.Prime]`), `(M i) ^ p = M i`;
   * `cubic_exists_invertible_slice_of_rank_eq`: in the cubic concise case (`a = r` with
     invertible factor matrices `U, V, W`), there exists `α : Fin r → K` making
     `∑ i, α i • A i` invertible.
-/

open Matrix Finset

namespace MM333Round3Theorems

/-! ## Part 1: Complete Theorem 1 over `ZMod 3` (`1 ≤ m`, `4 ≤ k`, `13 ≤ m + 3 * k`) -/

section CartanChar3

/-- Frobenius entrywise pairing `⟪X, A⟫ = ∑ i j, X i j * A i j`. -/
def pair {R : Type*} [CommRing R] {n : ℕ} (X A : Matrix (Fin n) (Fin n) R) : R :=
  ∑ i, ∑ j, X i j * A i j

lemma pair_sub_right {R : Type*} [CommRing R] {n : ℕ}
    (X A B : Matrix (Fin n) (Fin n) R) :
    pair X (A - B) = pair X A - pair X B := by
  simp only [pair, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- A `C_3`-invariant trilinear decomposition of `⟨3, 3, 3⟩` over `ZMod 3` into
`m` fixed cubes `u_r^{\otimes 3}` and `k` free `C_3`-orbits `(a_s, b_s, c_s)`. -/
def IsC3Decomp (m k : ℕ)
    (u : Fin m → Matrix (Fin 3) (Fin 3) (ZMod 3))
    (a b c : Fin k → Matrix (Fin 3) (Fin 3) (ZMod 3)) : Prop :=
  ∀ A B C : Matrix (Fin 3) (Fin 3) (ZMod 3),
    (A * B * C).trace =
      (∑ r : Fin m, pair (u r) A * pair (u r) B * pair (u r) C) +
      (∑ s : Fin k,
        (pair (a s) A * pair (b s) B * pair (c s) C +
         pair (b s) A * pair (c s) B * pair (a s) C +
         pair (c s) A * pair (a s) B * pair (b s) C))

/-- Trace-convention Brent equations for a `C_3`-invariant family of `m + 3 * k` terms. -/
def IsC3BrentTrace (m k : ℕ)
    (u : Fin m → Matrix (Fin 3) (Fin 3) (ZMod 3))
    (a b c : Fin k → Matrix (Fin 3) (Fin 3) (ZMod 3)) : Prop :=
  ∀ i j l p q r : Fin 3,
    (∑ t : Fin m, u t i j * u t l p * u t q r) +
    (∑ s : Fin k,
      (a s i j * b s l p * c s q r +
       b s i j * c s l p * a s q r +
       c s i j * a s l p * b s q r)) =
    if j = l ∧ p = q ∧ r = i then 1 else 0

private lemma pair_triple_expand (X Y Z A B C : Matrix (Fin 3) (Fin 3) (ZMod 3)) :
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

private lemma sum_comm6 {ι : Type*} [Fintype ι]
    (f : ι → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ZMod 3) :
    (∑ t : ι, ∑ i, ∑ j, ∑ l, ∑ p, ∑ q, ∑ r, f t i j l p q r) =
    ∑ i, ∑ j, ∑ l, ∑ p, ∑ q, ∑ r, ∑ t : ι, f t i j l p q r := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.sum_comm]

/-- Every `C_3`-invariant solution to the 729 Brent equations satisfies `IsC3Decomp`. -/
theorem isC3Decomp_of_brentTrace {m k : ℕ}
    {u : Fin m → Matrix (Fin 3) (Fin 3) (ZMod 3)}
    {a b c : Fin k → Matrix (Fin 3) (Fin 3) (ZMod 3)}
    (h : IsC3BrentTrace m k u a b c) : IsC3Decomp m k u a b c := by
  intro A B C
  have hrhs :
      (∑ t : Fin m, pair (u t) A * pair (u t) B * pair (u t) C) +
      (∑ s : Fin k,
        (pair (a s) A * pair (b s) B * pair (c s) C +
         pair (b s) A * pair (c s) B * pair (a s) C +
         pair (c s) A * pair (a s) B * pair (b s) C)) =
      ∑ i, ∑ j, ∑ l, ∑ p, ∑ q, ∑ r,
        A i j * B l p * C q r * (if j = l ∧ p = q ∧ r = i then 1 else 0) := by
    simp only [pair_triple_expand, Finset.sum_add_distrib]
    rw [sum_comm6 (fun t i j l p q r ↦ A i j * B l p * C q r * (u t i j * u t l p * u t q r)),
      sum_comm6 (fun s i j l p q r ↦ A i j * B l p * C q r * (a s i j * b s l p * c s q r)),
      sum_comm6 (fun s i j l p q r ↦ A i j * B l p * C q r * (b s i j * c s l p * a s q r)),
      sum_comm6 (fun s i j l p q r ↦ A i j * B l p * C q r * (c s i j * a s l p * b s q r))]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun p _ ↦
      Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← h i j l p q r]
    simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_add]
  rw [hrhs]
  symm
  have hlhs : (A * B * C).trace = ∑ i, ∑ j, ∑ p, A i j * B j p * C p i := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
  rw [hlhs]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_eq_single_of_mem p (Finset.mem_univ p)]
    · rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · simp
      · intro r _ hri; simp [hri]
    · intro q _ hqp; refine Finset.sum_eq_zero fun r _ ↦ ?_; simp [Ne.symm hqp]
  · intro l _ hlj; refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦
      Finset.sum_eq_zero fun r _ ↦ ?_; simp [Ne.symm hlj]

/-- **Theorem 1(a) (`1 ≤ m`)**: over `ZMod 3`, every `C_3`-invariant decomposition of `⟨3, 3, 3⟩`
has at least one `σ`-fixed cube (`m ≥ 1`). -/
theorem char3_c3_fixed_count_ge_one {m k : ℕ}
    {u : Fin m → Matrix (Fin 3) (Fin 3) (ZMod 3)}
    {a b c : Fin k → Matrix (Fin 3) (Fin 3) (ZMod 3)}
    (h : IsC3Decomp m k u a b c) : 1 ≤ m := by
  by_contra hm
  have hm0 : m = 0 := by omega
  subst hm0
  let E00 : Matrix (Fin 3) (Fin 3) (ZMod 3) := Matrix.of ![![1, 0, 0], ![0, 0, 0], ![0, 0, 0]]
  have hE := h E00 E00 E00
  have h3 : ∀ s : Fin k,
      pair (a s) E00 * pair (b s) E00 * pair (c s) E00 +
      pair (b s) E00 * pair (c s) E00 * pair (a s) E00 +
      pair (c s) E00 * pair (a s) E00 * pair (b s) E00 = 0 := by
    intro s
    have hmul :
        pair (a s) E00 * pair (b s) E00 * pair (c s) E00 +
        pair (b s) E00 * pair (c s) E00 * pair (a s) E00 +
        pair (c s) E00 * pair (a s) E00 * pair (b s) E00 =
        (3 : ZMod 3) * (pair (a s) E00 * pair (b s) E00 * pair (c s) E00) := by ring
    rw [hmul]
    change (0 : ZMod 3) * _ = 0
    simp
  simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, h3, Finset.sum_const_zero] at hE
  have htr : (E00 * E00 * E00).trace = (1 : ZMod 3) := by decide
  rw [htr] at hE
  exact absurd hE (by decide)

/-- The 3×3 determinant of pairings `(a ∧ b ∧ c)(A, B, C)`. -/
def wedge3 (a b c A B C : Matrix (Fin 3) (Fin 3) (ZMod 3)) : ZMod 3 :=
  pair a A * pair b B * pair c C +
  pair b A * pair c B * pair a C +
  pair c A * pair a B * pair b C -
  pair a B * pair b A * pair c C -
  pair b B * pair c A * pair a C -
  pair c B * pair a A * pair b C

/-- Antisymmetrizing `IsC3Decomp` over `(A, B)` eliminates every `σ`-fixed cube and yields
the Cartan 3-form identity `Tr([A, B] C) = ∑ s, (a_s ∧ b_s ∧ c_s)(A, B, C)`. -/
lemma cartan_antisym {m k : ℕ}
    {u : Fin m → Matrix (Fin 3) (Fin 3) (ZMod 3)}
    {a b c : Fin k → Matrix (Fin 3) (Fin 3) (ZMod 3)}
    (h : IsC3Decomp m k u a b c)
    (A B C : Matrix (Fin 3) (Fin 3) (ZMod 3)) :
    ((A * B - B * A) * C).trace = ∑ s : Fin k, wedge3 (a s) (b s) (c s) A B C := by
  have hsub := congrArg₂ (· - ·) (h A B C) (h B A C)
  have htr : (A * B * C).trace - (B * A * C).trace = ((A * B - B * A) * C).trace := by
    rw [sub_mul, Matrix.trace_sub]
  rw [htr] at hsub
  rw [hsub]
  have hfix :
      (∑ r : Fin m, pair (u r) A * pair (u r) B * pair (u r) C) -
      (∑ r : Fin m, pair (u r) B * pair (u r) A * pair (u r) C) = 0 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero fun r _ ↦ by ring
  have hfree :
      (∑ s : Fin k,
        (pair (a s) A * pair (b s) B * pair (c s) C +
         pair (b s) A * pair (c s) B * pair (a s) C +
         pair (c s) A * pair (a s) B * pair (b s) C)) -
      (∑ s : Fin k,
        (pair (a s) B * pair (b s) A * pair (c s) C +
         pair (b s) B * pair (c s) A * pair (a s) C +
         pair (c s) B * pair (a s) A * pair (b s) C)) =
      ∑ s : Fin k, wedge3 (a s) (b s) (c s) A B C := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    unfold wedge3; ring
  calc
    ((∑ r : Fin m, pair (u r) A * pair (u r) B * pair (u r) C) +
      ∑ s : Fin k,
        (pair (a s) A * pair (b s) B * pair (c s) C +
         pair (b s) A * pair (c s) B * pair (a s) C +
         pair (c s) A * pair (a s) B * pair (b s) C)) -
    ((∑ r : Fin m, pair (u r) B * pair (u r) A * pair (u r) C) +
      ∑ s : Fin k,
        (pair (a s) B * pair (b s) A * pair (c s) C +
         pair (b s) B * pair (c s) A * pair (a s) C +
         pair (c s) B * pair (a s) A * pair (b s) C))
      = ((∑ r : Fin m, pair (u r) A * pair (u r) B * pair (u r) C) -
         (∑ r : Fin m, pair (u r) B * pair (u r) A * pair (u r) C)) +
        ((∑ s : Fin k,
          (pair (a s) A * pair (b s) B * pair (c s) C +
           pair (b s) A * pair (c s) B * pair (a s) C +
           pair (c s) A * pair (a s) B * pair (b s) C)) -
         (∑ s : Fin k,
          (pair (a s) B * pair (b s) A * pair (c s) C +
           pair (b s) B * pair (c s) A * pair (a s) C +
           pair (c s) B * pair (a s) A * pair (b s) C))) := by ring
    _ = 0 + ∑ s : Fin k, wedge3 (a s) (b s) (c s) A B C := by rw [hfix, hfree]
    _ = ∑ s : Fin k, wedge3 (a s) (b s) (c s) A B C := zero_add _

/-- Explicit basis `B_0, ..., B_6` of the 7-dimensional complement `W ⊂ sl_3(𝔽_3)` of `⟨I_3⟩`:
the 6 root vectors `E_{01}, E_{02}, E_{10}, E_{12}, E_{20}, E_{21}` plus `H_1 = E_{00} - E_{11}`. -/
def basisW : Fin 7 → Matrix (Fin 3) (Fin 3) (ZMod 3)
  | 0 => Matrix.of ![![0, 1, 0], ![0, 0, 0], ![0, 0, 0]]
  | 1 => Matrix.of ![![0, 0, 1], ![0, 0, 0], ![0, 0, 0]]
  | 2 => Matrix.of ![![0, 0, 0], ![1, 0, 0], ![0, 0, 0]]
  | 3 => Matrix.of ![![0, 0, 0], ![0, 0, 1], ![0, 0, 0]]
  | 4 => Matrix.of ![![0, 0, 0], ![0, 0, 0], ![1, 0, 0]]
  | 5 => Matrix.of ![![0, 0, 0], ![0, 0, 0], ![0, 1, 0]]
  | 6 => Matrix.of ![![1, 0, 0], ![0, 2, 0], ![0, 0, 0]]

/-- Linear combination in `W`: `linComb x = ∑ a : Fin 7, x a • basisW a`. -/
def linComb (x : Fin 7 → ZMod 3) : Matrix (Fin 3) (Fin 3) (ZMod 3) :=
  ∑ a : Fin 7, x a • basisW a

/-- Closed-form table of `ω_3(B_a, B_b, B_c) = Tr([B_a, B_b] B_c)` on `W`. -/
def omegaW : Fin 7 → Fin 7 → Fin 7 → ZMod 3
  | 0, 2, 6 => 2 | 0, 3, 4 => 1 | 0, 4, 3 => 2 | 0, 6, 2 => 1
  | 1, 2, 5 => 2 | 1, 4, 6 => 1 | 1, 5, 2 => 1 | 1, 6, 4 => 2
  | 2, 0, 6 => 1 | 2, 1, 5 => 1 | 2, 5, 1 => 2 | 2, 6, 0 => 2
  | 3, 0, 4 => 2 | 3, 4, 0 => 1 | 3, 5, 6 => 2 | 3, 6, 5 => 1
  | 4, 0, 3 => 1 | 4, 1, 6 => 2 | 4, 3, 0 => 2 | 4, 6, 1 => 1
  | 5, 1, 2 => 2 | 5, 2, 1 => 1 | 5, 3, 6 => 1 | 5, 6, 3 => 2
  | 6, 0, 2 => 2 | 6, 1, 4 => 1 | 6, 2, 0 => 1 | 6, 3, 5 => 2
  | 6, 4, 1 => 2 | 6, 5, 3 => 1
  | _, _, _ => 0

/-- Kernel-checked equality of `omegaW` with `Tr([B_a, B_b] B_c)` across all `7^3 = 343` triples. -/
lemma omegaW_eq_trace : ∀ a b c : Fin 7,
    ((basisW a * basisW b - basisW b * basisW a) * basisW c).trace = omegaW a b c := by
  decide +kernel

lemma omegaW_diag : ∀ a b : Fin 7, omegaW a b b = 0 := by decide +kernel

lemma omegaW_skew : ∀ a b c : Fin 7, omegaW a c b = - omegaW a b c := by decide +kernel

/-- The `7 × 7` skew-symmetric matrix `M_x(i, j) = ω_3(linComb x, B_i, B_j)`. -/
def matX (x : Fin 7 → ZMod 3) (i j : Fin 7) : ZMod 3 :=
  ∑ a : Fin 7, x a * omegaW a i j

lemma matX_eq_trace (x : Fin 7 → ZMod 3) (i j : Fin 7) :
    ((linComb x * basisW i - basisW i * linComb x) * basisW j).trace = matX x i j := by
  unfold linComb matX
  simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    ← Finset.sum_sub_distrib, ← smul_sub, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [omegaW_eq_trace]

lemma matX_diag (x : Fin 7 → ZMod 3) (i : Fin 7) : matX x i i = 0 := by
  simp [matX, omegaW_diag]

lemma matX_skew (x : Fin 7 → ZMod 3) (i j : Fin 7) : matX x j i = - matX x i j := by
  unfold matX
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [omegaW_skew, mul_neg]

/-- The Pfaffian of the `4 × 4` principal minor of `matX x` on `q : Fin 4 → Fin 7`. -/
def pfaffian (x : Fin 7 → ZMod 3) (q : Fin 4 → Fin 7) : ZMod 3 :=
  matX x (q 0) (q 1) * matX x (q 2) (q 3) -
  matX x (q 0) (q 2) * matX x (q 1) (q 3) +
  matX x (q 0) (q 3) * matX x (q 1) (q 2)

/-- For any `4 × 4` skew-symmetric matrix over any commutative ring, `det N = pfaffian^2`. -/
lemma det_fin4_skew {R : Type*} [CommRing R] (N : Matrix (Fin 4) (Fin 4) R)
    (hdiag : ∀ i : Fin 4, N i i = 0) (hskew : ∀ i j : Fin 4, N j i = - N i j) :
    N.det = (N 0 1 * N 2 3 - N 0 2 * N 1 3 + N 0 3 * N 1 2) ^ 2 := by
  have h00 := hdiag 0; have h11 := hdiag 1; have h22 := hdiag 2; have h33 := hdiag 3
  have h10 := hskew 0 1; have h20 := hskew 0 2; have h30 := hskew 0 3
  have h21 := hskew 1 2; have h31 := hskew 1 3; have h32 := hskew 2 3
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.submatrix_apply, Matrix.det_fin_three,
    Fin.succAbove_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue]
  have hs1 : (1 : Fin 4).succAbove = fun j : Fin 3 ↦ match j with | 0 => 0 | 1 => 2 | 2 => 3 := by
    funext j; fin_cases j <;> rfl
  have hs2 : (2 : Fin 4).succAbove = fun j : Fin 3 ↦ match j with | 0 => 0 | 1 => 1 | 2 => 3 := by
    funext j; fin_cases j <;> rfl
  have hs3 : (3 : Fin 4).succAbove = fun j : Fin 3 ↦ match j with | 0 => 0 | 1 => 1 | 2 => 2 := by
    funext j; fin_cases j <;> rfl
  have hv3 : (3 : Fin 4).val = 3 := rfl
  have h2succ : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  simp only [hs1, hs2, hs3, hv3, h2succ, h00, h11, h22, h33, h10, h20, h30, h21, h31, h32]
  ring

private lemma matX_sum7 (x : Fin 7 → ZMod 3) (i j : Fin 7) :
    matX x i j =
      x 0 * omegaW 0 i j + x 1 * omegaW 1 i j + x 2 * omegaW 2 i j +
      x 3 * omegaW 3 i j + x 4 * omegaW 4 i j + x 5 * omegaW 5 i j +
      x 6 * omegaW 6 i j := by
  unfold matX
  rw [Fin.sum_univ_seven]

/-- Seven explicit `4`-tuples in `Fin 7` whose Pfaffian minors witness rank `≥ 4` for every
nonzero `x ∈ W`. -/
private def q0 : Fin 4 → Fin 7 | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 6
private def q1 : Fin 4 → Fin 7 | 0 => 2 | 1 => 4 | 2 => 5 | 3 => 6
private def q2 : Fin 4 → Fin 7 | 0 => 0 | 1 => 1 | 2 => 5 | 3 => 6
private def q3 : Fin 4 → Fin 7 | 0 => 0 | 1 => 4 | 2 => 5 | 3 => 6
private def q4 : Fin 4 → Fin 7 | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 6
private def q5 : Fin 4 → Fin 7 | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 6
private def q6 : Fin 4 → Fin 7 | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4

private lemma pf_q0 (x : Fin 7 → ZMod 3) : pfaffian x q0 = 2 * (x 0) ^ 2 := by
  simp only [pfaffian, q0, matX_sum7, omegaW]; ring

private lemma pf_q1 (x : Fin 7 → ZMod 3) : pfaffian x q1 = (x 1) ^ 2 := by
  simp only [pfaffian, q1, matX_sum7, omegaW]
  have h1 : ∀ t : ZMod 3, -(t * 2 * t) = t ^ 2 := by decide
  trans (-(x 1 * 2 * x 1))
  · ring
  · exact h1 (x 1)

private lemma pf_q2 (x : Fin 7 → ZMod 3) : pfaffian x q2 = (x 2) ^ 2 := by
  simp only [pfaffian, q2, matX_sum7, omegaW]; ring

private lemma pf_q3 (x : Fin 7 → ZMod 3) : pfaffian x q3 = (x 3) ^ 2 := by
  simp only [pfaffian, q3, matX_sum7, omegaW]
  have h1 : ∀ t : ZMod 3, t ^ 2 * 4 = t ^ 2 := by decide
  trans ((x 3) ^ 2 * 4)
  · ring
  · exact h1 (x 3)

private lemma pf_q4 (x : Fin 7 → ZMod 3) : pfaffian x q4 = (x 4) ^ 2 := by
  simp only [pfaffian, q4, matX_sum7, omegaW]
  have h1 : ∀ t : ZMod 3, -(t * (t * 2)) = t ^ 2 := by decide
  trans (-(x 4 * (x 4 * 2)))
  · ring
  · exact h1 (x 4)

private lemma pf_q5 (x : Fin 7 → ZMod 3) : pfaffian x q5 = 2 * (x 5) ^ 2 := by
  simp only [pfaffian, q5, matX_sum7, omegaW]; ring

private lemma pf_q6 (x : Fin 7 → ZMod 3) : pfaffian x q6 = (x 6) ^ 2 + x 3 * x 5 := by
  simp only [pfaffian, q6, matX_sum7, omegaW]
  have h1 : ∀ a b c : ZMod 3, a * b * 4 - c ^ 2 * 2 = c ^ 2 + a * b := by decide
  trans (x 3 * x 5 * 4 - (x 6) ^ 2 * 2)
  · ring
  · exact h1 (x 3) (x 5) (x 6)

/-- Explicit 7-quadric algebraic witness: EVERY nonzero `x ∈ (Fin 7 → ZMod 3)` has a `4 × 4`
principal minor of `ι_x(ω_3|_W)` with nonzero Pfaffian (hence rank `≥ 4`). -/
theorem exists_nonzero_pfaffian (x : Fin 7 → ZMod 3) (hx : x ≠ 0) :
    ∃ q : Fin 4 → Fin 7, pfaffian x q ≠ 0 := by
  by_cases h0 : x 0 ≠ 0
  · exact ⟨q0, by rw [pf_q0]; exact mul_ne_zero (by decide) (pow_ne_zero 2 h0)⟩
  by_cases h1 : x 1 ≠ 0
  · exact ⟨q1, by rw [pf_q1]; exact pow_ne_zero 2 h1⟩
  by_cases h2 : x 2 ≠ 0
  · exact ⟨q2, by rw [pf_q2]; exact pow_ne_zero 2 h2⟩
  by_cases h3 : x 3 ≠ 0
  · exact ⟨q3, by rw [pf_q3]; exact pow_ne_zero 2 h3⟩
  by_cases h4 : x 4 ≠ 0
  · exact ⟨q4, by rw [pf_q4]; exact pow_ne_zero 2 h4⟩
  by_cases h5 : x 5 ≠ 0
  · exact ⟨q5, by rw [pf_q5]; exact mul_ne_zero (by decide) (pow_ne_zero 2 h5)⟩
  push Not at h0 h1 h2 h3 h4 h5
  have h6 : x 6 ≠ 0 := by
    intro h6
    apply hx; funext i; fin_cases i <;> assumption
  exact ⟨q6, by rw [pf_q6, h3, zero_mul, add_zero]; exact pow_ne_zero 2 h6⟩

/-- Any `4 × 4` matrix whose entries arise from a single decomposable 3-form `wedge3 α β γ X`
has zero determinant (rank `≤ 3 < 4`). -/
lemma det_eq_zero_of_single_wedge3
    (α β γ X : Matrix (Fin 3) (Fin 3) (ZMod 3))
    (q : Fin 4 → Fin 7)
    (N : Matrix (Fin 4) (Fin 4) (ZMod 3))
    (hN : ∀ r s : Fin 4, N r s = wedge3 α β γ X (basisW (q r)) (basisW (q s))) :
    N.det = 0 := by
  let g : (Fin 4 → ZMod 3) → (Fin 3 → ZMod 3) := fun d t ↦
    match t with
    | 0 => ∑ r : Fin 4, d r * pair α (basisW (q r))
    | 1 => ∑ r : Fin 4, d r * pair β (basisW (q r))
    | 2 => ∑ r : Fin 4, d r * pair γ (basisW (q r))
  have hcard : Fintype.card (Fin 3 → ZMod 3) < Fintype.card (Fin 4 → ZMod 3) := by
    simp [ZMod.card]
  obtain ⟨d₁, d₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard
  let d : Fin 4 → ZMod 3 := d₁ - d₂
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hne
  have hα : ∑ r : Fin 4, d r * pair α (basisW (q r)) = 0 := by
    have h0 := congrFun heq 0
    dsimp [g] at h0
    simp only [d, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, h0, sub_self]
  have hβ : ∑ r : Fin 4, d r * pair β (basisW (q r)) = 0 := by
    have h1 := congrFun heq 1
    dsimp [g] at h1
    simp only [d, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, h1, sub_self]
  have hγ : ∑ r : Fin 4, d r * pair γ (basisW (q r)) = 0 := by
    have h2 := congrFun heq 2
    dsimp [g] at h2
    simp only [d, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, h2, sub_self]
  have hmulVec : Nᵀ *ᵥ d = 0 := by
    ext s
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply, hN]
    have hsplit : ∀ r : Fin 4,
        wedge3 α β γ X (basisW (q r)) (basisW (q s)) * d r =
        (d r * pair α (basisW (q r))) * (pair γ X * pair β (basisW (q s)) - pair β X * pair γ (basisW (q s))) +
        (d r * pair β (basisW (q r))) * (pair α X * pair γ (basisW (q s)) - pair γ X * pair α (basisW (q s))) +
        (d r * pair γ (basisW (q r))) * (pair β X * pair α (basisW (q s)) - pair α X * pair β (basisW (q s))) := by
      intro r; unfold wedge3; ring
    simp only [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, hα, hβ, hγ, zero_mul, add_zero]
  have hdet_smul : N.det • d = 0 := by
    have h1 : Nᵀ.adjugate *ᵥ (Nᵀ *ᵥ d) = 0 := by rw [hmulVec, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.det_transpose,
      Matrix.smul_mulVec, Matrix.one_mulVec] at h1
    exact h1
  by_contra hdet_ne
  apply hd_ne
  ext r
  have hr := congrFun hdet_smul r
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hr
  exact (mul_eq_zero.mp hr).resolve_left hdet_ne

/-- **Theorem 1(b) (`4 ≤ k`)**: over `ZMod 3`, every `C_3`-invariant decomposition of `⟨3, 3, 3⟩`
requires at least `4` free `C_3`-orbits (`k ≥ 4`). -/
theorem char3_c3_cartan_k_ge_four {m k : ℕ}
    {u : Fin m → Matrix (Fin 3) (Fin 3) (ZMod 3)}
    {a b c : Fin k → Matrix (Fin 3) (Fin 3) (ZMod 3)}
    (h : IsC3Decomp m k u a b c) : 4 ≤ k := by
  by_contra hk
  have hk3 : k ≤ 3 := by omega
  let getA (idx : ℕ) : Matrix (Fin 3) (Fin 3) (ZMod 3) :=
    if hi : idx < k then a ⟨idx, hi⟩ else 0
  let getB (idx : ℕ) : Matrix (Fin 3) (Fin 3) (ZMod 3) :=
    if hi : idx < k then b ⟨idx, hi⟩ else 0
  let getC (idx : ℕ) : Matrix (Fin 3) (Fin 3) (ZMod 3) :=
    if hi : idx < k then c ⟨idx, hi⟩ else 0
  let f : (Fin 7 → ZMod 3) → (Fin 6 → ZMod 3) := fun x j ↦
    match j with
    | 0 => pair (getA 0) (linComb x)
    | 1 => pair (getB 0) (linComb x)
    | 2 => pair (getC 0) (linComb x)
    | 3 => pair (getA 1) (linComb x)
    | 4 => pair (getB 1) (linComb x)
    | 5 => pair (getC 1) (linComb x)
  have hcard : Fintype.card (Fin 6 → ZMod 3) < Fintype.card (Fin 7 → ZMod 3) := by
    simp [ZMod.card]
  obtain ⟨x₁, x₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  let x : Fin 7 → ZMod 3 := x₁ - x₂
  have hx_ne : x ≠ 0 := sub_ne_zero.mpr hne
  have hlin_sub : linComb x = linComb x₁ - linComb x₂ := by
    simp only [linComb, x, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
  have hkill : ∀ (M : Matrix (Fin 3) (Fin 3) (ZMod 3)),
      pair M (linComb x₁) = pair M (linComb x₂) → pair M (linComb x) = 0 := by
    intro M hM; rw [hlin_sub, pair_sub_right, hM, sub_self]
  have ha0 : pair (getA 0) (linComb x) = 0 := hkill _ (congrFun heq 0)
  have hb0 : pair (getB 0) (linComb x) = 0 := hkill _ (congrFun heq 1)
  have hc0 : pair (getC 0) (linComb x) = 0 := hkill _ (congrFun heq 2)
  have ha1 : pair (getA 1) (linComb x) = 0 := hkill _ (congrFun heq 3)
  have hb1 : pair (getB 1) (linComb x) = 0 := hkill _ (congrFun heq 4)
  have hc1 : pair (getC 1) (linComb x) = 0 := hkill _ (congrFun heq 5)
  have hsingle : ∀ i j : Fin 7,
      matX x i j = wedge3 (getA 2) (getB 2) (getC 2) (linComb x) (basisW i) (basisW j) := by
    intro i j
    rw [← matX_eq_trace, cartan_antisym h]
    have hkill_s : ∀ s : Fin k, s.val < 2 →
        wedge3 (a s) (b s) (c s) (linComb x) (basisW i) (basisW j) = 0 := by
      intro s hs
      have hval : s.val = 0 ∨ s.val = 1 := by omega
      rcases hval with h0 | h1
      · have hk0 : 0 < k := by omega
        have hs0 : s = ⟨0, hk0⟩ := Fin.ext h0
        rw [hs0]
        have ha' : pair (a ⟨0, hk0⟩) (linComb x) = 0 := by simpa [getA, hk0] using ha0
        have hb' : pair (b ⟨0, hk0⟩) (linComb x) = 0 := by simpa [getB, hk0] using hb0
        have hc' : pair (c ⟨0, hk0⟩) (linComb x) = 0 := by simpa [getC, hk0] using hc0
        unfold wedge3; rw [ha', hb', hc']; ring
      · have hk1 : 1 < k := by omega
        have hs1 : s = ⟨1, hk1⟩ := Fin.ext h1
        rw [hs1]
        have ha' : pair (a ⟨1, hk1⟩) (linComb x) = 0 := by simpa [getA, hk1] using ha1
        have hb' : pair (b ⟨1, hk1⟩) (linComb x) = 0 := by simpa [getB, hk1] using hb1
        have hc' : pair (c ⟨1, hk1⟩) (linComb x) = 0 := by simpa [getC, hk1] using hc1
        unfold wedge3; rw [ha', hb', hc']; ring
    by_cases hk2 : 2 < k
    · rw [Finset.sum_eq_single_of_mem ⟨2, hk2⟩ (Finset.mem_univ _)]
      · simp [getA, getB, getC, hk2]
      · intro s _ hsne
        have hlt : s.val < 2 := by
          have : s.val ≠ 2 := fun hv ↦ hsne (Fin.ext hv)
          omega
        exact hkill_s s hlt
    · have hzero : ∑ s : Fin k, wedge3 (a s) (b s) (c s) (linComb x) (basisW i) (basisW j) = 0 :=
        Finset.sum_eq_zero fun s _ ↦ hkill_s s (by omega)
      rw [hzero]
      simp [getA, getB, getC, hk2, wedge3, pair]
  obtain ⟨q, hpf⟩ := exists_nonzero_pfaffian x hx_ne
  let N : Matrix (Fin 4) (Fin 4) (ZMod 3) := Matrix.of fun r s ↦ matX x (q r) (q s)
  have hdet_ne : N.det ≠ 0 := by
    have hdet_pf : N.det = (pfaffian x q) ^ 2 :=
      det_fin4_skew N (fun r ↦ matX_diag x (q r)) (fun r s ↦ matX_skew x (q r) (q s))
    rw [hdet_pf]
    exact pow_ne_zero 2 hpf
  have hdet_eq : N.det = 0 :=
    det_eq_zero_of_single_wedge3 (getA 2) (getB 2) (getC 2) (linComb x) q N
      (fun r s ↦ hsingle (q r) (q s))
  exact hdet_ne hdet_eq

/-- **Complete Theorem 1 over `ZMod 3` (`13 ≤ m + 3 * k`)**: every `C_3`-invariant decomposition
of `⟨3, 3, 3⟩` over `ZMod 3` into `m` fixed cubes and `k` free `C_3`-orbits has rank `≥ 13`. -/
theorem char3_c3_rank_ge_thirteen {m k : ℕ}
    {u : Fin m → Matrix (Fin 3) (Fin 3) (ZMod 3)}
    {a b c : Fin k → Matrix (Fin 3) (Fin 3) (ZMod 3)}
    (h : IsC3Decomp m k u a b c) : 13 ≤ m + 3 * k := by
  have hm := char3_c3_fixed_count_ge_one h
  have hk := char3_c3_cartan_k_ge_four h
  omega

/-- Direct corollary from the 729 Brent equations (`IsC3BrentTrace`). -/
theorem char3_c3_brentTrace_rank_ge_thirteen {m k : ℕ}
    {u : Fin m → Matrix (Fin 3) (Fin 3) (ZMod 3)}
    {a b c : Fin k → Matrix (Fin 3) (Fin 3) (ZMod 3)}
    (h : IsC3BrentTrace m k u a b c) : 13 ≤ m + 3 * k :=
  char3_c3_rank_ge_thirteen (isC3Decomp_of_brentTrace h)

end CartanChar3

/-! ## Part 2: Generalized `(a, r, r)` Minimal-Rank Slice Theorem (auxiliary; not used in the paper) -/

section GeneralizedSliceTheorem

variable {K : Type*} [Field K] {a r : ℕ}

/-- Matrix form of a rank-`r` decomposition of slices `A : Fin a → Matrix (Fin r) (Fin r) K`. -/
lemma slice_eq_mul_diag_mul_transpose
    (A : Fin a → Matrix (Fin r) (Fin r) K)
    (u : Fin r → Fin a → K) (v w : Fin r → Fin r → K)
    (hT : ∀ (i : Fin a) (x y : Fin r), A i x y = ∑ t : Fin r, u t i * v t x * w t y)
    (i : Fin a) :
    A i = Matrix.of (fun x t ↦ v t x) * Matrix.diagonal (fun t ↦ u t i) *
          (Matrix.of (fun y t ↦ w t y))ᵀ := by
  ext x y
  rw [hT i x y, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Matrix.mul_diagonal]
  simp only [Matrix.of_apply, Matrix.transpose_apply]
  ring

lemma slice_linComb_eq_mul_diag_mul_transpose
    (A : Fin a → Matrix (Fin r) (Fin r) K)
    (u : Fin r → Fin a → K) (v w : Fin r → Fin r → K)
    (hT : ∀ (i : Fin a) (x y : Fin r), A i x y = ∑ t : Fin r, u t i * v t x * w t y)
    (α : Fin a → K) :
    (∑ i : Fin a, α i • A i) =
      Matrix.of (fun x t ↦ v t x) *
      Matrix.diagonal (fun t ↦ ∑ i : Fin a, α i * u t i) *
      (Matrix.of (fun y t ↦ w t y))ᵀ := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hT,
    Matrix.mul_diagonal, Matrix.of_apply, Matrix.transpose_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Key conjugate-diagonal identity: when `S = ∑ i, α i • A i` is invertible (`IsUnit S.det`),
each `S⁻¹ * A i` is conjugate via `Wᵀ` to a diagonal matrix `D_α⁻¹ * D_i`. -/
lemma inv_mul_slice_eq_conj_diagonal
    (A : Fin a → Matrix (Fin r) (Fin r) K)
    (u : Fin r → Fin a → K) (v w : Fin r → Fin r → K)
    (hT : ∀ (i : Fin a) (x y : Fin r), A i x y = ∑ t : Fin r, u t i * v t x * w t y)
    (α : Fin a → K)
    (hS : IsUnit (∑ i : Fin a, α i • A i).det) :
    let W : Matrix (Fin r) (Fin r) K := Matrix.of fun y t ↦ w t y
    let S : Matrix (Fin r) (Fin r) K := ∑ i : Fin a, α i • A i
    let d : Fin a → Fin r → K := fun i t ↦ (∑ j : Fin a, α j * u t j)⁻¹ * u t i
    IsUnit Wᵀ.det ∧ ∀ i : Fin a, S⁻¹ * A i = (Wᵀ)⁻¹ * Matrix.diagonal (d i) * Wᵀ := by
  intro W S d
  let V : Matrix (Fin r) (Fin r) K := Matrix.of fun x t ↦ v t x
  let dα : Fin r → K := fun t ↦ ∑ j : Fin a, α j * u t j
  let Dα : Matrix (Fin r) (Fin r) K := Matrix.diagonal dα
  have hSfac : S = V * Dα * Wᵀ := slice_linComb_eq_mul_diag_mul_transpose A u v w hT α
  have hdetS : S.det = V.det * Dα.det * Wᵀ.det := by
    rw [hSfac, Matrix.det_mul, Matrix.det_mul]
  have hunit_mul : IsUnit (V.det * Dα.det) ∧ IsUnit Wᵀ.det :=
    IsUnit.mul_iff.mp (hdetS ▸ hS)
  have hV : IsUnit V.det := (IsUnit.mul_iff.mp hunit_mul.1).1
  have hDα : IsUnit Dα.det := (IsUnit.mul_iff.mp hunit_mul.1).2
  have hWt : IsUnit Wᵀ.det := hunit_mul.2
  have hdα_ne : ∀ t : Fin r, dα t ≠ 0 := by
    intro t ht
    have h0 : Dα.det = 0 := by
      rw [Matrix.det_diagonal]
      exact Finset.prod_eq_zero (Finset.mem_univ t) ht
    exact hDα.ne_zero h0
  have hDα_inv : Dα⁻¹ = Matrix.diagonal (fun t ↦ (dα t)⁻¹) := by
    have hmul : Matrix.diagonal (fun t ↦ (dα t)⁻¹) * Dα = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext x y
      simp only [Matrix.diagonal, Matrix.of_apply, Matrix.one_apply]
      split_ifs with hxy
      · subst hxy; exact inv_mul_cancel₀ (hdα_ne x)
      · rfl
    calc Dα⁻¹ = 1 * Dα⁻¹ := (Matrix.one_mul _).symm
      _ = (Matrix.diagonal (fun t ↦ (dα t)⁻¹) * Dα) * Dα⁻¹ := by rw [hmul]
      _ = Matrix.diagonal (fun t ↦ (dα t)⁻¹) * (Dα * Dα⁻¹) := Matrix.mul_assoc _ _ _
      _ = Matrix.diagonal (fun t ↦ (dα t)⁻¹) * 1 := by rw [Matrix.mul_nonsing_inv Dα hDα]
      _ = Matrix.diagonal (fun t ↦ (dα t)⁻¹) := Matrix.mul_one _
  have hS_inv : S⁻¹ = (Wᵀ)⁻¹ * Dα⁻¹ * V⁻¹ := by
    have hmul : ((Wᵀ)⁻¹ * Dα⁻¹ * V⁻¹) * S = 1 := by
      rw [hSfac]
      calc ((Wᵀ)⁻¹ * Dα⁻¹ * V⁻¹) * (V * Dα * Wᵀ)
          = (Wᵀ)⁻¹ * (Dα⁻¹ * ((V⁻¹ * V) * Dα)) * Wᵀ := by simp only [Matrix.mul_assoc]
        _ = (Wᵀ)⁻¹ * (Dα⁻¹ * (1 * Dα)) * Wᵀ := by rw [Matrix.nonsing_inv_mul V hV]
        _ = (Wᵀ)⁻¹ * (Dα⁻¹ * Dα) * Wᵀ := by rw [Matrix.one_mul]
        _ = (Wᵀ)⁻¹ * 1 * Wᵀ := by rw [Matrix.nonsing_inv_mul Dα hDα]
        _ = (Wᵀ)⁻¹ * Wᵀ := by rw [Matrix.mul_one]
        _ = 1 := Matrix.nonsing_inv_mul Wᵀ hWt
    calc S⁻¹ = 1 * S⁻¹ := (Matrix.one_mul _).symm
      _ = (((Wᵀ)⁻¹ * Dα⁻¹ * V⁻¹) * S) * S⁻¹ := by rw [hmul]
      _ = ((Wᵀ)⁻¹ * Dα⁻¹ * V⁻¹) * (S * S⁻¹) := Matrix.mul_assoc _ _ _
      _ = ((Wᵀ)⁻¹ * Dα⁻¹ * V⁻¹) * 1 := by rw [Matrix.mul_nonsing_inv S hS]
      _ = (Wᵀ)⁻¹ * Dα⁻¹ * V⁻¹ := Matrix.mul_one _
  refine ⟨hWt, fun i ↦ ?_⟩
  rw [hS_inv, slice_eq_mul_diag_mul_transpose A u v w hT i]
  calc ((Wᵀ)⁻¹ * Dα⁻¹ * V⁻¹) * (V * Matrix.diagonal (fun t ↦ u t i) * Wᵀ)
      = (Wᵀ)⁻¹ * (Dα⁻¹ * ((V⁻¹ * V) * Matrix.diagonal (fun t ↦ u t i))) * Wᵀ := by
        simp only [Matrix.mul_assoc]
    _ = (Wᵀ)⁻¹ * (Dα⁻¹ * (1 * Matrix.diagonal (fun t ↦ u t i))) * Wᵀ := by
        rw [Matrix.nonsing_inv_mul V hV]
    _ = (Wᵀ)⁻¹ * (Matrix.diagonal (fun t ↦ (dα t)⁻¹) * Matrix.diagonal (fun t ↦ u t i)) * Wᵀ := by
        rw [Matrix.one_mul, hDα_inv]
    _ = (Wᵀ)⁻¹ * Matrix.diagonal (d i) * Wᵀ := by
        rw [Matrix.diagonal_mul_diagonal]

/-- **Generalized `(a, r, r)` Minimal-Rank Slice Theorem (Part 1, Commutativity, over any `[Field K]`)**:
If `A_0, ..., A_{a-1} ∈ M_r(K)` have a rank-`r` decomposition and `S = ∑_i α_i A_i` is invertible,
then the normalized slices `M_i = S⁻¹ A_i` pairwise commute. -/
theorem slice_commute_of_rank_eq
    (A : Fin a → Matrix (Fin r) (Fin r) K)
    (u : Fin r → Fin a → K) (v w : Fin r → Fin r → K)
    (hT : ∀ (i : Fin a) (x y : Fin r), A i x y = ∑ t : Fin r, u t i * v t x * w t y)
    (α : Fin a → K)
    (hS : IsUnit (∑ i : Fin a, α i • A i).det) :
    let S := ∑ i : Fin a, α i • A i
    ∀ i j : Fin a, (S⁻¹ * A i) * (S⁻¹ * A j) = (S⁻¹ * A j) * (S⁻¹ * A i) := by
  intro S i j
  obtain ⟨hWt, hconj⟩ := inv_mul_slice_eq_conj_diagonal A u v w hT α hS
  let W : Matrix (Fin r) (Fin r) K := Matrix.of fun y t ↦ w t y
  let d : Fin a → Fin r → K := fun k t ↦ (∑ l : Fin a, α l * u t l)⁻¹ * u t k
  rw [hconj i, hconj j]
  have hmul_diag : ∀ p q : Fin a,
      ((Wᵀ)⁻¹ * Matrix.diagonal (d p) * Wᵀ) * ((Wᵀ)⁻¹ * Matrix.diagonal (d q) * Wᵀ) =
      (Wᵀ)⁻¹ * Matrix.diagonal (fun t ↦ d p t * d q t) * Wᵀ := by
    intro p q
    calc ((Wᵀ)⁻¹ * Matrix.diagonal (d p) * Wᵀ) * ((Wᵀ)⁻¹ * Matrix.diagonal (d q) * Wᵀ)
        = (Wᵀ)⁻¹ * (Matrix.diagonal (d p) * ((Wᵀ * (Wᵀ)⁻¹) * Matrix.diagonal (d q))) * Wᵀ := by
          simp only [Matrix.mul_assoc]
      _ = (Wᵀ)⁻¹ * (Matrix.diagonal (d p) * (1 * Matrix.diagonal (d q))) * Wᵀ := by
          rw [Matrix.mul_nonsing_inv Wᵀ hWt]
      _ = (Wᵀ)⁻¹ * (Matrix.diagonal (d p) * Matrix.diagonal (d q)) * Wᵀ := by
          rw [Matrix.one_mul]
      _ = (Wᵀ)⁻¹ * Matrix.diagonal (fun t ↦ d p t * d q t) * Wᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
  rw [hmul_diag i j, hmul_diag j i]
  have hcomm : (fun t : Fin r ↦ d i t * d j t) = (fun t : Fin r ↦ d j t * d i t) := by
    funext t; exact mul_comm (d i t) (d j t)
  rw [hcomm]

/-- Helper: power of a conjugate matrix `((P⁻¹ * D * P) ^ n = P⁻¹ * D^n * P)`. -/
lemma conj_pow {n : ℕ} (P D : Matrix (Fin r) (Fin r) K) (hP : IsUnit P.det) :
    (P⁻¹ * D * P) ^ n = P⁻¹ * D ^ n * P := by
  induction n with
  | zero =>
    simp only [pow_zero, Matrix.mul_one, Matrix.nonsing_inv_mul P hP]
  | succ k ih =>
    rw [pow_succ, pow_succ, ih]
    calc (P⁻¹ * D ^ k * P) * (P⁻¹ * D * P)
        = P⁻¹ * (D ^ k * ((P * P⁻¹) * D)) * P := by simp only [Matrix.mul_assoc]
      _ = P⁻¹ * (D ^ k * (1 * D)) * P := by rw [Matrix.mul_nonsing_inv P hP]
      _ = P⁻¹ * (D ^ k * D) * P := by rw [Matrix.one_mul]

/-- **Generalized `(a, r, r)` Minimal-Rank Slice Theorem (Part 1, Frobenius over `ZMod p`)**:
Over `ZMod p` (`[Fact p.Prime]`), if `A_0, ..., A_{a-1} ∈ M_r(ZMod p)` have a rank-`r`
decomposition and `S = ∑_i α_i A_i` is invertible, then `(S⁻¹ * A_i) ^ p = S⁻¹ * A_i`. -/
theorem slice_frob_of_rank_eq_zmod {p : ℕ} [Fact p.Prime]
    (A : Fin a → Matrix (Fin r) (Fin r) (ZMod p))
    (u : Fin r → Fin a → ZMod p) (v w : Fin r → Fin r → ZMod p)
    (hT : ∀ (i : Fin a) (x y : Fin r), A i x y = ∑ t : Fin r, u t i * v t x * w t y)
    (α : Fin a → ZMod p)
    (hS : IsUnit (∑ i : Fin a, α i • A i).det) :
    let S := ∑ i : Fin a, α i • A i
    ∀ i : Fin a, (S⁻¹ * A i) ^ p = S⁻¹ * A i := by
  intro S i
  obtain ⟨hWt, hconj⟩ := inv_mul_slice_eq_conj_diagonal A u v w hT α hS
  let W : Matrix (Fin r) (Fin r) (ZMod p) := Matrix.of fun y t ↦ w t y
  let d : Fin a → Fin r → ZMod p := fun k t ↦ (∑ l : Fin a, α l * u t l)⁻¹ * u t k
  rw [hconj i, conj_pow Wᵀ (Matrix.diagonal (d i)) hWt, Matrix.diagonal_pow]
  have hfp : d i ^ p = d i := by
    funext t; exact ZMod.pow_card (d i t)
  rw [hfp]

/-- **Generalized `(a, r, r)` Minimal-Rank Slice Theorem (Part 2, Cubic Concise Existence)**:
In the cubic concise case `a = r`, if `A_0, ..., A_{r-1} ∈ M_r(K)` admit a rank-`r`
decomposition with invertible factor matrices `U, V, W`, then there exists `α : Fin r → K`
making `∑_i α_i A_i` invertible. (Contrapositively, a singular cubic slice space implies
no rank-`r` decomposition exists.) -/
theorem cubic_exists_invertible_slice_of_rank_eq
    (A : Fin r → Matrix (Fin r) (Fin r) K)
    (u v w : Fin r → Fin r → K)
    (hT : ∀ (i x y : Fin r), A i x y = ∑ t : Fin r, u t i * v t x * w t y)
    (hU : IsUnit (Matrix.of (fun t i ↦ u t i)).det)
    (hV : IsUnit (Matrix.of (fun x t ↦ v t x)).det)
    (hW : IsUnit (Matrix.of (fun y t ↦ w t y)).det) :
    ∃ α : Fin r → K, IsUnit (∑ i : Fin r, α i • A i).det := by
  let U : Matrix (Fin r) (Fin r) K := Matrix.of fun t i ↦ u t i
  let V : Matrix (Fin r) (Fin r) K := Matrix.of fun x t ↦ v t x
  let W : Matrix (Fin r) (Fin r) K := Matrix.of fun y t ↦ w t y
  let ones : Fin r → K := fun _ ↦ 1
  refine ⟨U⁻¹ *ᵥ ones, ?_⟩
  rw [slice_linComb_eq_mul_diag_mul_transpose A u v w hT (U⁻¹ *ᵥ ones)]
  have hd : (fun t : Fin r ↦ ∑ i : Fin r, (U⁻¹ *ᵥ ones) i * u t i) = fun _ ↦ 1 := by
    funext t
    have hmul : U *ᵥ (U⁻¹ *ᵥ ones) = ones := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv U hU, Matrix.one_mulVec]
    have ht := congrFun hmul t
    simpa only [Matrix.mulVec, dotProduct, U, Matrix.of_apply, mul_comm, ones] using ht
  rw [hd, Matrix.diagonal_one, Matrix.mul_one, Matrix.det_mul, Matrix.det_transpose]
  exact hV.mul hW

end GeneralizedSliceTheorem

end MM333Round3Theorems

#print axioms MM333Round3Theorems.isC3Decomp_of_brentTrace
#print axioms MM333Round3Theorems.char3_c3_fixed_count_ge_one
#print axioms MM333Round3Theorems.exists_nonzero_pfaffian
#print axioms MM333Round3Theorems.char3_c3_cartan_k_ge_four
#print axioms MM333Round3Theorems.char3_c3_rank_ge_thirteen
#print axioms MM333Round3Theorems.char3_c3_brentTrace_rank_ge_thirteen
#print axioms MM333Round3Theorems.slice_commute_of_rank_eq
#print axioms MM333Round3Theorems.slice_frob_of_rank_eq_zmod
#print axioms MM333Round3Theorems.cubic_exists_invertible_slice_of_rank_eq
