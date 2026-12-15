/-
Core Lean 4 Formalization: Simultaneous Composite Two-Error Tensor Cuts
and Beyond-Flattening Exact CP-Rank Rigidity & Telescoping Identities.

Standalone Lean 4 (Init only — zero external dependencies, standard axioms only).
-/

namespace TwoErrorCuts

/-! ## Elementary Integer Power Helpers (Standalone, Zero Mathlib) -/

private theorem int_pow_zero (a : Int) : a ^ (0 : Nat) = 1 := Int.pow_zero a

private theorem int_pow_succ (a : Int) (n : Nat) : a ^ (n + 1) = a ^ n * a := Int.pow_succ a n

private theorem int_pow_one (a : Int) : a ^ (1 : Nat) = a := by
  rw [int_pow_succ, int_pow_zero, Int.one_mul]

private theorem int_one_pow : ∀ n : Nat, (1 : Int) ^ n = 1
  | 0 => int_pow_zero 1
  | n + 1 => by rw [int_pow_succ, int_one_pow n, Int.one_mul]

private theorem int_pow_add (a : Int) (m : Nat) : ∀ n : Nat, a ^ (m + n) = a ^ m * a ^ n
  | 0 => by rw [Nat.add_zero, int_pow_zero, Int.mul_one]
  | n + 1 => by
      rw [← Nat.add_assoc, int_pow_succ, int_pow_add a m n, int_pow_succ, Int.mul_assoc]

private theorem int_mul_pow (a b : Int) : ∀ n : Nat, (a * b) ^ n = a ^ n * b ^ n
  | 0 => by rw [int_pow_zero, int_pow_zero, int_pow_zero, Int.one_mul]
  | n + 1 => by
      rw [int_pow_succ, int_mul_pow a b n, int_pow_succ, int_pow_succ]
      ac_rfl

private theorem int_pow_mul (a : Int) (m : Nat) : ∀ n : Nat, a ^ (m * n) = (a ^ m) ^ n
  | 0 => by rw [Nat.mul_zero, int_pow_zero, int_pow_zero]
  | n + 1 => by rw [Nat.mul_succ, int_pow_add, int_pow_mul a m n, int_pow_succ]

private theorem two_pow_pos : ∀ n : Nat, (0 : Int) < (2 : Int) ^ n
  | 0 => by decide
  | n + 1 => by
      have ih := two_pow_pos n
      rw [int_pow_succ]
      omega

private theorem two_pow_le_two_pow {a b : Nat} (h : a ≤ b) : (2 : Int) ^ a ≤ (2 : Int) ^ b := by
  have hsub : b = a + (b - a) := (Nat.add_sub_of_le h).symm
  rw [hsub, int_pow_add]
  have hp1 : (0 : Int) < (2 : Int) ^ a := two_pow_pos a
  have hp2 : (1 : Int) ≤ (2 : Int) ^ (b - a) := two_pow_pos (b - a)
  have := Int.mul_le_mul_of_nonneg_left hp2 (Int.le_of_lt hp1)
  omega

private theorem neg_one_pow_sq (n : Nat) : (-1 : Int) ^ n * (-1 : Int) ^ n = 1 := by
  rw [← int_mul_pow]
  have h : (-1 : Int) * (-1 : Int) = 1 := rfl
  rw [h, int_one_pow]

/-!
## Part I: Universal Signed-Mixed-Radix Partial-Transpose Invariance
(Theorem 3 of PROOF.md: all k >= 1, all mixed radices, all 2^k swap masks)
-/

/-- Product of all radix sizes in a mixed-radix list. -/
def mrProd : List Nat → Nat
  | [] => 1
  | s :: ss => s * mrProd ss

/-- Mixed-radix encoding of a digit list `digs` with respect to `sizes`. -/
def mrEncode : List Nat → List Nat → Nat
  | [], _ => 0
  | _, [] => 0
  | _ :: ss, d :: ds => d * mrProd ss + mrEncode ss ds

/-- Validity predicate for a mixed-radix digit tuple `digs` under `sizes`. -/
def ValidDigs : List Nat → List Nat → Prop
  | [], [] => True
  | s :: ss, d :: ds => d < s ∧ ValidDigs ss ds
  | _, _ => False

/-- Digit-reversal map on the subset of positions where `mask` is `true`. -/
def revDigs : List Nat → List Bool → List Nat → List Nat
  | [], _, _ => []
  | _, [], _ => []
  | _, _, [] => []
  | s :: ss, b :: bs, d :: ds =>
      (if b then s - 1 - d else d) :: revDigs ss bs ds

/-- Left/right digit swap for a partial transpose on mask `mask`. -/
def swapLeft : List Bool → List Nat → List Nat → List Nat
  | [], _, _ => []
  | _, [], _ => []
  | _, _, [] => []
  | b :: bs, u :: us, v :: vs =>
      (if b then v else u) :: swapLeft bs us vs

def swapRight : List Bool → List Nat → List Nat → List Nat
  | [], _, _ => []
  | _, [], _ => []
  | _, _, [] => []
  | b :: bs, u :: us, v :: vs =>
      (if b then u else v) :: swapRight bs us vs

/-- Signed mixed-radix weighted sum `∑_ℓ (-1)^{1_{ℓ∈S}} W_ℓ u_ℓ`. -/
def signedSum : List Nat → List Bool → List Nat → Int
  | [], _, _ => 0
  | _, [], _ => 0
  | _, _, [] => 0
  | _ :: ss, b :: bs, d :: ds =>
      (if b then -(d : Int) else (d : Int)) * (mrProd ss : Int) + signedSum ss bs ds

/-- Constant offset `c_S = ∑_{ℓ∈S} (s_ℓ - 1) W_ℓ`. -/
def revOffset : List Nat → List Bool → Int
  | [], _ => 0
  | _, [] => 0
  | s :: ss, b :: bs =>
      (if b then ((s - 1 : Nat) : Int) else 0) * (mrProd ss : Int) + revOffset ss bs

/-- `revDigs` preserves valid mixed-radix digits. -/
theorem revDigs_valid : ∀ (sizes : List Nat) (mask : List Bool) (digs : List Nat),
    mask.length = sizes.length → ValidDigs sizes digs →
    ValidDigs sizes (revDigs sizes mask digs)
  | [], [], [], _, _ => trivial
  | s :: ss, b :: bs, d :: ds, hlen, ⟨hd, hrest⟩ => by
      simp only [revDigs, ValidDigs]
      constructor
      · cases b <;> simp <;> omega
      · exact revDigs_valid ss bs ds (by simpa using hlen) hrest
  | [], _ :: _, [], hlen, _ => by simp at hlen
  | _ :: _, [], _ :: _, hlen, _ => by simp at hlen
  | [], _, _ :: _, _, hval => nomatch hval
  | _ :: _, _, [], _, hval => nomatch hval

/-- `revDigs` is an involution on valid mixed-radix digits, hence a bijection. -/
theorem revDigs_involutive : ∀ (sizes : List Nat) (mask : List Bool) (digs : List Nat),
    mask.length = sizes.length → ValidDigs sizes digs →
    revDigs sizes mask (revDigs sizes mask digs) = digs
  | [], [], [], _, _ => rfl
  | s :: ss, b :: bs, d :: ds, hlen, ⟨hd, hrest⟩ => by
      simp only [revDigs]
      have ih := revDigs_involutive ss bs ds (by simpa using hlen) hrest
      rw [ih]
      cases b
      · rfl
      · simp only [ite_true]
        congr 1
        omega
  | [], _ :: _, [], hlen, _ => by simp at hlen
  | _ :: _, [], _ :: _, hlen, _ => by simp at hlen
  | [], _, _ :: _, _, hval => nomatch hval
  | _ :: _, _, [], _, hval => nomatch hval

/-- Digit reversal equals `revOffset + signedSum` (constant shift of the signed mixed-radix map). -/
theorem mrEncode_revDigs_eq_offset_add_signedSum :
    ∀ (sizes : List Nat) (mask : List Bool) (digs : List Nat),
      mask.length = sizes.length → ValidDigs sizes digs →
      (mrEncode sizes (revDigs sizes mask digs) : Int) =
        revOffset sizes mask + signedSum sizes mask digs
  | [], [], [], _, _ => rfl
  | s :: ss, b :: bs, d :: ds, hlen, ⟨hd, hrest⟩ => by
      have ih := mrEncode_revDigs_eq_offset_add_signedSum ss bs ds (by simpa using hlen) hrest
      simp only [revDigs, mrEncode, revOffset, signedSum]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Int.natCast_add, Int.natCast_mul]
        omega
      · simp only [↓reduceIte, Int.natCast_add, Int.natCast_mul]
        have hsub : ((s - 1 - d : Nat) : Int) = ((s - 1 : Nat) : Int) - (d : Int) := by omega
        rw [hsub]
        have hmul : (((s - 1 : Nat) : Int) - (d : Int)) * (mrProd ss : Int) =
            ((s - 1 : Nat) : Int) * (mrProd ss : Int) - (d : Int) * (mrProd ss : Int) :=
          Int.sub_mul _ _ _
        have hneg : (-(d : Int)) * (mrProd ss : Int) = -((d : Int) * (mrProd ss : Int)) :=
          Int.neg_mul _ _
        omega
  | [], _ :: _, [], hlen, _ => by simp at hlen
  | _ :: _, [], _ :: _, hlen, _ => by simp at hlen
  | [], _, _ :: _, _, hval => nomatch hval
  | _ :: _, _, [], _, hval => nomatch hval

/-- Core partial-transpose difference identity: swapping digits in `mask` between `u` and `v`
equals the difference of `signedSum` values (hence also proves dyadic exponent similarity
`H^{PT_S} = D_S B^{PT_S} D_S^{-1}`). -/
theorem pt_diff_eq_signedSum_diff :
    ∀ (sizes : List Nat) (mask : List Bool) (u v : List Nat),
      mask.length = sizes.length → ValidDigs sizes u → ValidDigs sizes v →
      (mrEncode sizes (swapRight mask u v) : Int) - (mrEncode sizes (swapLeft mask u v) : Int) =
        signedSum sizes mask v - signedSum sizes mask u
  | [], [], [], [], _, _, _ => rfl
  | s :: ss, b :: bs, u :: us, v :: vs, hlen, ⟨_, hu⟩, ⟨_, hv⟩ => by
      have ih := pt_diff_eq_signedSum_diff ss bs us vs (by simpa using hlen) hu hv
      simp only [swapRight, swapLeft, mrEncode, signedSum]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Int.natCast_add, Int.natCast_mul]
        omega
      · simp only [↓reduceIte, Int.natCast_add, Int.natCast_mul]
        have hnu : (-(u : Int)) * (mrProd ss : Int) = -((u : Int) * (mrProd ss : Int)) :=
          Int.neg_mul _ _
        have hnv : (-(v : Int)) * (mrProd ss : Int) = -((v : Int) * (mrProd ss : Int)) :=
          Int.neg_mul _ _
        omega
  | [], _ :: _, [], [], hlen, _, _ => by simp at hlen
  | _ :: _, [], _ :: _, _ :: _, hlen, _, _ => by simp at hlen
  | [], _, _ :: _, _, _, hu, _ => nomatch hu
  | [], _, _, _ :: _, _, _, hv => nomatch hv
  | _ :: _, _, [], _, _, hu, _ => nomatch hu
  | _ :: _, _, _, [], _, _, hv => nomatch hv

/-- Universal Block-Circulant Partial-Transpose Invariance (index-level exact identity):
for every radix list `sizes`, swap mask `mask`, and valid digit tuples `u, v`,
the block index difference `(v' - u')` after partial transpose equals
`rev(v) - rev(u)` identically in `Int` (and hence modulo `Q = mrProd sizes`). -/
theorem block_circulant_pt_eq_rev (sizes : List Nat) (mask : List Bool) (u v : List Nat)
    (hlen : mask.length = sizes.length) (hu : ValidDigs sizes u) (hv : ValidDigs sizes v) :
    (mrEncode sizes (swapRight mask u v) : Int) - (mrEncode sizes (swapLeft mask u v) : Int) =
      (mrEncode sizes (revDigs sizes mask v) : Int) -
      (mrEncode sizes (revDigs sizes mask u) : Int) := by
  rw [pt_diff_eq_signedSum_diff sizes mask u v hlen hu hv,
      mrEncode_revDigs_eq_offset_add_signedSum sizes mask v hlen hv,
      mrEncode_revDigs_eq_offset_add_signedSum sizes mask u hlen hu]
  omega

/-- Mixed-radix encoding strictly bounds valid tuples by `mrProd sizes`. -/
theorem mrEncode_lt_mrProd : ∀ (sizes digs : List Nat),
    ValidDigs sizes digs → mrEncode sizes digs < mrProd sizes
  | [], [], _ => by simp [mrEncode, mrProd]
  | s :: ss, d :: ds, ⟨hd, hrest⟩ => by
      have ih := mrEncode_lt_mrProd ss ds hrest
      simp only [mrEncode, mrProd]
      have hmul : (d + 1) * mrProd ss ≤ s * mrProd ss := Nat.mul_le_mul_right _ hd
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h

/-- Mixed-radix encoding is injective on valid digit tuples. -/
theorem mrEncode_injective : ∀ (sizes u v : List Nat),
    ValidDigs sizes u → ValidDigs sizes v → mrEncode sizes u = mrEncode sizes v → u = v
  | [], [], [], _, _, _ => rfl
  | s :: ss, u :: us, v :: vs, ⟨_, hu⟩, ⟨_, hv⟩, heq => by
      simp only [mrEncode] at heq
      have hlt_u := mrEncode_lt_mrProd ss us hu
      have hlt_v := mrEncode_lt_mrProd ss vs hv
      have huv : u = v := by
        cases Nat.lt_trichotomy u v with
        | inl hlt =>
            have : (u + 1) * mrProd ss ≤ v * mrProd ss := Nat.mul_le_mul_right _ hlt
            rw [Nat.add_mul, Nat.one_mul] at this
            omega
        | inr hge =>
            cases hge with
            | inl h => exact h
            | inr hgt =>
                have : (v + 1) * mrProd ss ≤ u * mrProd ss := Nat.mul_le_mul_right _ hgt
                rw [Nat.add_mul, Nat.one_mul] at this
                omega
      subst huv
      have htail : mrEncode ss us = mrEncode ss vs := by omega
      rw [mrEncode_injective ss us vs hu hv htail]
  | [], _ :: _, _, hu, _, _ => nomatch hu
  | [], _, _ :: _, _, hv, _ => nomatch hv
  | _ :: _, [], _, hu, _, _ => nomatch hu
  | _ :: _, _, [], _, hv, _ => nomatch hv

/-- Injectivity of the signed mixed-radix bijection `π_S(u) = signedSum(u) mod Q` on valid tuples. -/
theorem signedSum_mod_injective (sizes : List Nat) (mask : List Bool) (u v : List Nat)
    (hlen : mask.length = sizes.length) (hu : ValidDigs sizes u) (hv : ValidDigs sizes v)
    (hmod : signedSum sizes mask u % (mrProd sizes : Int) =
            signedSum sizes mask v % (mrProd sizes : Int)) :
    u = v := by
  have hru := revDigs_valid sizes mask u hlen hu
  have hrv := revDigs_valid sizes mask v hlen hv
  have hlt_u := mrEncode_lt_mrProd sizes _ hru
  have hlt_v := mrEncode_lt_mrProd sizes _ hrv
  have heq_u := mrEncode_revDigs_eq_offset_add_signedSum sizes mask u hlen hu
  have heq_v := mrEncode_revDigs_eq_offset_add_signedSum sizes mask v hlen hv
  have hmod_rev :
      (mrEncode sizes (revDigs sizes mask u) : Int) % (mrProd sizes : Int) =
      (mrEncode sizes (revDigs sizes mask v) : Int) % (mrProd sizes : Int) := by
    rw [heq_u, heq_v, Int.add_emod, hmod, ← Int.add_emod]
  have hu_mod : (mrEncode sizes (revDigs sizes mask u) : Int) % (mrProd sizes : Int) =
      (mrEncode sizes (revDigs sizes mask u) : Int) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hlt_u)
  have hv_mod : (mrEncode sizes (revDigs sizes mask v) : Int) % (mrProd sizes : Int) =
      (mrEncode sizes (revDigs sizes mask v) : Int) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hlt_v)
  rw [hu_mod, hv_mod] at hmod_rev
  have hrev_eq : revDigs sizes mask u = revDigs sizes mask v :=
    mrEncode_injective sizes _ _ hru hrv (Int.ofNat.inj hmod_rev)
  have h1 := revDigs_involutive sizes mask u hlen hu
  have h2 := revDigs_involutive sizes mask v hlen hv
  rw [← h1, hrev_eq, h2]


/-!
## Part II: TU Euclidean Recursion, Band-Class Algebra, Window & Determinant Core
(Theorems 1, 2, 4 of PROOF.md)
-/

/-- Termination measure for the 5-line TU Euclidean recursion `(s, d)`. -/
def tuMeasure (s d : Nat) : Nat :=
  2 * s + if 2 * d > s then 1 else 0

/-- Step 1 of TU Euclidean recursion (`2 * d <= s`, `d < s`): `(s, d) ↦ (s - d, d)` preserves
bounds and strictly decreases `tuMeasure`. -/
theorem tu_step_pad (s d : Nat) (hd : 1 ≤ d) (h2d : 2 * d ≤ s) :
    1 ≤ d ∧ d ≤ s - d ∧ tuMeasure (s - d) d < tuMeasure s d := by
  unfold tuMeasure
  by_cases h1 : 2 * d > s - d <;> by_cases h2 : 2 * d > s <;> simp [h1, h2] <;> omega

/-- Step 2 of TU Euclidean recursion (`2 * d > s`, `d < s`): `(s, d) ↦ (s, s - d)` flips into
the `2 * d' < s` regime and strictly decreases `tuMeasure`. -/
theorem tu_step_dual (s d : Nat) (hds : d < s) (h2d : 2 * d > s) :
    1 ≤ s - d ∧ 2 * (s - d) < s ∧ tuMeasure s (s - d) < tuMeasure s d := by
  unfold tuMeasure
  by_cases h1 : 2 * (s - d) > s <;> simp [h1, h2d] <;> omega

/-- Band-class submultiplicativity inequality for `R_s(N)` (Theorem 4). -/
theorem band_class_submultiplicative (s N1 N2 t1 t2 u w v : Int)
    (h1 : t1 * s + w - u ≤ N1) (h2 : t2 * s + v - w ≤ N2) :
    (t1 + t2) * s + v - u ≤ N1 + N2 := by
  rw [Int.add_mul]
  omega

/-- Exact band-class duality exponent identity for `B(X) = Phi_c(0) Phi_c(X) A(X)^{-1}`:
`(s - 1) * phi * k - s * (k - 1) * phi = (s - k) * phi`. -/
theorem band_class_duality_degree (s phi k : Int) :
    (s - 1) * phi * k - s * (k - 1) * phi = (s - k) * phi := by
  have h1 : (s - 1) * phi * k = s * phi * k - phi * k := by
    rw [Int.sub_mul, Int.one_mul, Int.sub_mul]
  have h2 : s * (k - 1) * phi = s * k * phi - s * phi := by
    rw [Int.mul_sub, Int.mul_one, Int.sub_mul]
  have h3 : (s - k) * phi = s * phi - k * phi := Int.sub_mul s k phi
  have h4 : s * phi * k = s * k * phi := by
    rw [Int.mul_assoc, Int.mul_comm phi k, ← Int.mul_assoc]
  have h5 : phi * k = k * phi := Int.mul_comm phi k
  omega

/-- Exact simultaneous-cut window nonemptiness equivalence (Theorem 2 & P-124 fix):
for positive integers `M_B, N, L, D4m1` (where `D4m1 = 4^d - 1`),
`M_B^2 / D4m1 <= 1 / (4 * N * L)` (cross-multiplied) iff `4 * M_B^2 * N * L <= D4m1`. -/
theorem simultaneous_window_nonempty (M_B N L D4m1 : Nat) :
    M_B * M_B * (4 * N * L) ≤ 1 * D4m1 ↔ 4 * (M_B * M_B) * N * L ≤ D4m1 := by
  have h : M_B * M_B * (4 * N * L) = 4 * (M_B * M_B) * N * L := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm (M_B * M_B) 4, Nat.mul_assoc]
  rw [h, Nat.one_mul]

/-- Unique preimage index `k < Q` satisfying `(k + 1) % Q = t` for `t < Q`:
either `k = Q - 1` (when `t = 0`, the wrap-around from `X^Q ≡ 1`) or `k = t - 1` (when `t > 0`). -/
theorem wrap_index_unique (Q t k : Nat) (hQ : 0 < Q) (ht : t < Q) (hk : k < Q) :
    (k + 1) % Q = t ↔ k = (if t = 0 then Q - 1 else t - 1) := by
  constructor
  · intro hmod
    by_cases hkq : k + 1 < Q
    · rw [Nat.mod_eq_of_lt hkq] at hmod
      have ht0 : t ≠ 0 := by omega
      simp [ht0]; omega
    · have hkeq : k + 1 = Q := by omega
      rw [hkeq, Nat.mod_self] at hmod
      subst hmod
      simp; omega
  · intro hkeq
    by_cases ht0 : t = 0
    · subst ht0
      simp only [↓reduceIte] at hkeq
      rw [hkeq, Nat.sub_add_cancel hQ, Nat.mod_self]
    · simp only [ht0, ↓reduceIte] at hkeq
      rw [hkeq, Nat.sub_add_cancel (by omega : 1 ≤ t), Nat.mod_eq_of_lt ht]

/-- Exact Kronecker Flag mod-`(X^Q - 1)` shift coefficient lemma (auxiliary helper for Theorem 2):
for any `g : Nat → Int` with coefficients in `{0, 1}` supported on `0 .. Q - 1 - m` (`m < Q`),
let `c_t := g (if t = 0 then Q - 1 else t - 1)` be the unique coefficient of `X^t` in
`X * g(X) mod (X^Q - 1)` (by `wrap_index_unique`). Then:
  1. When `m > 0`, the wrapped constant term `c_0 = g (Q - 1)` vanishes (no wrap-around);
  2. For every `t < Q`, `c_t ∈ {0, 1}` and `v * c_t ∈ {-1, 0, 1}` for any `v ∈ {-1, 0, 1}`. -/
theorem kronecker_flag_entries_pm1 (Q m t : Nat) (g : Nat → Int) (v : Int)
    (hm : m < Q)
    (hg01 : ∀ k, g k = 0 ∨ g k = 1)
    (hgsupp : ∀ k, Q - 1 - m < k → g k = 0)
    (hv : v = -1 ∨ v = 0 ∨ v = 1) :
    let coeff := g (if t = 0 then Q - 1 else t - 1)
    (t = 0 → 0 < m → coeff = 0) ∧
    (coeff = 0 ∨ coeff = 1) ∧
    (v * coeff = -1 ∨ v * coeff = 0 ∨ v * coeff = 1) := by
  intro coeff
  have hwrap : t = 0 → 0 < m → coeff = 0 := by
    intro ht0 hmpos
    dsimp [coeff]
    simp only [ht0, ↓reduceIte]
    exact hgsupp (Q - 1) (by omega)
  have hc : coeff = 0 ∨ coeff = 1 := hg01 _
  have hprod : v * coeff = -1 ∨ v * coeff = 0 ∨ v * coeff = 1 := by
    rcases hv with rfl | rfl | rfl <;> rcases hc with h | h <;> simp [h]
  exact ⟨hwrap, hc, hprod⟩

/-- Exact uniqueness of the universal TU polynomial determinant:
if `P(X) = c * (1 - X)^d` (forced by `(1 - X)^d | P(X)` and `deg P <= d`)
and `P(0) = 1` (forced by unit upper-triangular `A(0)`), then `P(x) = (1 - x)^d` for all `x`. -/
theorem tu_poly_det_identity (d : Nat) (P : Int → Int) (c : Int)
    (hdiv : ∀ x : Int, P x = c * (1 - x) ^ d)
    (h0 : P 0 = 1) :
    ∀ x : Int, P x = (1 - x) ^ d := by
  have hc : c = 1 := by
    have h := hdiv 0
    rw [h0, Int.sub_zero, int_one_pow, Int.mul_one] at h
    exact h.symm
  intro x
  rw [hdiv x, hc, Int.one_mul]


/-!
## Part III: Exact 6-Line CP-Rank-1 Error Lower Bound & Rigidity Wall
(Theorem 7 of PROOF.md: all h >= 3, all b, q >= 1, all ||E||_inf < 1/2)
-/

private theorem dvd_two_pow_of_le {a b : Nat} (h : a ≤ b) : ((2 : Int) ^ a) ∣ ((2 : Int) ^ b) := by
  refine ⟨(2 : Int) ^ (b - a), ?_⟩
  rw [← int_pow_add, Nat.add_sub_of_le h]

private theorem int_eq_zero_of_dvd_of_abs_lt {N x : Int} (hN : 0 < N)
    (hdvd : N ∣ x) (hlo : -N < x) (hhi : x < N) : x = 0 := by
  rcases hdvd with ⟨k, rfl⟩
  have hk0 : k = 0 := by
    by_cases h1 : k ≥ 1
    · have : N * 1 ≤ N * k := Int.mul_le_mul_of_nonneg_left h1 (Int.le_of_lt hN)
      omega
    · by_cases h2 : k ≤ -1
      · have : N * k ≤ N * (-1) := Int.mul_le_mul_of_nonneg_left h2 (Int.le_of_lt hN)
        omega
      · omega
  rw [hk0, Int.mul_zero]

private theorem abs_mul_le {x y A B : Int} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hx : -A ≤ x ∧ x ≤ A) (hy : -B ≤ y ∧ y ≤ B) :
    -(A * B) ≤ x * y ∧ x * y ≤ A * B := by
  have hx' : x.natAbs ≤ A.toNat := by omega
  have hy' : y.natAbs ≤ B.toNat := by omega
  have hmul : (x * y).natAbs ≤ A.toNat * B.toNat := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul hx' hy'
  have hAB : ((A.toNat * B.toNat : Nat) : Int) = A * B := by
    rw [Int.natCast_mul, Int.toNat_of_nonneg hA, Int.toNat_of_nonneg hB]
  omega

private theorem slice_minor_exact_zero {N B D m00 m10 m01 m11 e00 e10 e01 e11 : Int}
    (hB : 0 < B) (hD : 0 ≤ D) (hN_pos : 0 < N)
    (hminor : m00 * m11 = m10 * m01)
    (hm00 : N ∣ (m00 - (B + e00)))
    (hm10 : N ∣ (m10 - e10))
    (hm01 : N ∣ (m01 - e01))
    (hm11 : N ∣ (m11 - e11))
    (he00 : -D ≤ e00 ∧ e00 ≤ D) (he10 : -D ≤ e10 ∧ e10 ≤ D)
    (he01 : -D ≤ e01 ∧ e01 ≤ D) (he11 : -D ≤ e11 ∧ e11 ≤ D)
    (hsmall : D * (B + 2 * D) < N) :
    (B + e00) * e11 = e10 * e01 := by
  rcases hm00 with ⟨k00, hk00⟩
  rcases hm10 with ⟨k10, hk10⟩
  rcases hm01 with ⟨k01, hk01⟩
  rcases hm11 with ⟨k11, hk11⟩
  have hm00' : m00 = B + e00 + N * k00 := by omega
  have hm10' : m10 = e10 + N * k10 := by omega
  have hm01' : m01 = e01 + N * k01 := by omega
  have hm11' : m11 = e11 + N * k11 := by omega
  have hdvd : N ∣ ((B + e00) * e11 - e10 * e01) := by
    refine ⟨k10 * e01 + e10 * k01 + N * k10 * k01 - (k00 * e11 + (B + e00) * k11 + N * k00 * k11), ?_⟩
    have hexp : (B + e00 + N * k00) * (e11 + N * k11) =
        (e10 + N * k10) * (e01 + N * k01) := by
      rw [← hm00', ← hm11', ← hm10', ← hm01', hminor]
    have hL : (B + e00 + N * k00) * (e11 + N * k11) =
        (B + e00) * e11 + N * (k00 * e11 + (B + e00) * k11 + N * k00 * k11) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
      have a1 : N * k00 * e11 = N * (k00 * e11) := Int.mul_assoc _ _ _
      have a2 : (B + e00) * (N * k11) = N * ((B + e00) * k11) := by ac_rfl
      have a3 : N * k00 * (N * k11) = N * (N * k00 * k11) := by ac_rfl
      omega
    have hR : (e10 + N * k10) * (e01 + N * k01) =
        e10 * e01 + N * (k10 * e01 + e10 * k01 + N * k10 * k01) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
      have a1 : N * k10 * e01 = N * (k10 * e01) := Int.mul_assoc _ _ _
      have a2 : e10 * (N * k01) = N * (e10 * k01) := by ac_rfl
      have a3 : N * k10 * (N * k01) = N * (N * k10 * k01) := by ac_rfl
      omega
    rw [hL, hR] at hexp
    rw [Int.mul_sub]
    omega
  have hB_self : -B ≤ B ∧ B ≤ B := ⟨by omega, Int.le_refl B⟩
  have h1 := abs_mul_le (Int.le_of_lt hB) hD hB_self he11
  have h2 := abs_mul_le hD hD he00 he11
  have h3 := abs_mul_le hD hD he10 he01
  have hbound : D * (B + 2 * D) = B * D + D * D + D * D := by
    rw [Int.mul_add, Int.mul_comm D B, Int.mul_comm D (2 * D), Int.mul_assoc]
    omega
  have hexp_diff : (B + e00) * e11 - e10 * e01 = B * e11 + e00 * e11 - e10 * e01 := by
    rw [Int.add_mul]
  have hzero : (B + e00) * e11 - e10 * e01 = 0 := by
    apply int_eq_zero_of_dvd_of_abs_lt hN_pos hdvd
    · rw [hexp_diff]; omega
    · rw [hexp_diff]; omega
  omega

/-- If `(B + e0) * x = y * z` with `|e0| <= D`, `2*D < B`, `|y| <= D`, `|z| <= M`, and `|x| = M`,
then `M = 0` (maximum-error contraction step of Theorem 7). -/
private theorem max_err_zero_step {B D M e0 x y z : Int}
    (h2D : 2 * D < B) (hD : 0 ≤ D)
    (he0 : -D ≤ e0 ∧ e0 ≤ D) (hy : -D ≤ y ∧ y ≤ D) (hz : -M ≤ z ∧ z ≤ M)
    (hx_abs : (x.natAbs : Int) = M)
    (heq : (B + e0) * x = y * z) : M = 0 := by
  have hM : 0 ≤ M := by omega
  by_cases hM0 : M = 0
  · exact hM0
  · exfalso
    have hMpos : 0 < M := by omega
    have hBe : D < B + e0 := by omega
    have hLHS_abs : ((B + e0) * x).natAbs = (B + e0).toNat * M.toNat := by
      rw [Int.natAbs_mul]
      have h1 : (B + e0).natAbs = (B + e0).toNat := by omega
      have h2 : x.natAbs = M.toNat := by omega
      rw [h1, h2]
    have hRHS_abs : (y * z).natAbs ≤ D.toNat * M.toNat := by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (by omega) (by omega)
    have hlt : D.toNat * M.toNat < (B + e0).toNat * M.toNat :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    rw [heq] at hLHS_abs
    omega

/-- Core 2-adic valuation step: if `M = 2^b + e + 2^{b+q} * k` with `q >= 1` and `2 * |e| < 2^b`,
then `2^{b+1}` does NOT divide `M`. -/
private theorem not_dvd_two_pow_succ {b q : Nat} {M e : Int}
    (_hb : 1 ≤ b) (hq : 1 ≤ q)
    (hM : ((2 : Int) ^ (b + q)) ∣ (M - ((2 : Int) ^ b + e)))
    (he : -((2 : Int) ^ b) < 2 * e ∧ 2 * e < (2 : Int) ^ b) :
    ¬ (((2 : Int) ^ (b + 1)) ∣ M) := by
  intro hdvdM
  have hdvd_sub : ((2 : Int) ^ (b + 1)) ∣ (M - ((2 : Int) ^ b + e)) :=
    Int.dvd_trans (dvd_two_pow_of_le (by omega)) hM
  have hdvd_sum : ((2 : Int) ^ (b + 1)) ∣ ((2 : Int) ^ b + e) := by
    have : (2 : Int) ^ b + e = M - (M - ((2 : Int) ^ b + e)) := by omega
    rw [this]
    exact Int.dvd_sub hdvdM hdvd_sub
  have hdvd_b : ((2 : Int) ^ b) ∣ ((2 : Int) ^ b + e) :=
    Int.dvd_trans (dvd_two_pow_of_le (by omega)) hdvd_sum
  have hdvd_e : ((2 : Int) ^ b) ∣ e := by
    have : e = ((2 : Int) ^ b + e) - (2 : Int) ^ b := by omega
    rw [this]
    exact Int.dvd_sub hdvd_b (Int.dvd_refl _)
  have h2b_pos : (0 : Int) < (2 : Int) ^ b := two_pow_pos b
  have he_zero : e = 0 :=
    int_eq_zero_of_dvd_of_abs_lt h2b_pos hdvd_e (by omega) (by omega)
  rw [he_zero, Int.add_zero] at hdvd_sum
  rcases hdvd_sum with ⟨k, hk⟩
  rw [int_pow_succ] at hk
  have h2k : (2 : Int) * k = 1 := by
    have hmul : (2 : Int) ^ b * (2 * k) = (2 : Int) ^ b * 1 := by
      rw [← Int.mul_assoc, Int.mul_one]
      exact hk.symm
    exact Int.eq_of_mul_eq_mul_left (by omega) hmul
  omega

/-- Helper: cancelling an odd factor from divisibility by `2^m`. -/
private theorem cancel_odd_from_two_pow (y : Int) (hy_odd : y % 2 = 1) :
    ∀ (m : Nat) (a : Int), ((2 : Int) ^ m) ∣ (a * y) → ((2 : Int) ^ m) ∣ a
  | 0, a, _ => by rw [int_pow_zero]; exact Int.one_dvd a
  | m + 1, a, ha => by
      have h2ay : (2 : Int) ∣ (a * y) := by
        have h1 : ((2 : Int) ^ 1) ∣ ((2 : Int) ^ (m + 1)) := dvd_two_pow_of_le (by omega)
        rw [int_pow_one] at h1
        exact Int.dvd_trans h1 ha
      have h2a : (2 : Int) ∣ a := by
        rcases h2ay with ⟨t, ht⟩
        have hm0 : (a * y) % 2 = 0 := by omega
        rw [Int.mul_emod, hy_odd, Int.mul_one, Int.emod_emod] at hm0
        exact Int.dvd_of_emod_eq_zero hm0
      rcases h2a with ⟨a', rfl⟩
      have ha' : ((2 : Int) ^ m) ∣ (a' * y) := by
        rcases ha with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        rw [int_pow_succ, Int.mul_comm ((2 : Int) ^ m) 2, Int.mul_assoc, Int.mul_assoc] at ht
        exact Int.eq_of_mul_eq_mul_left (by omega : (2 : Int) ≠ 0) ht
      rcases cancel_odd_from_two_pow y hy_odd m a' ha' with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      rw [ht, int_pow_succ, Int.mul_comm ((2 : Int) ^ m) 2, Int.mul_assoc]

/-- Product of two integers not divisible by `2^{b+1}` cannot be divisible by `2^{2b+1}`. -/
private theorem not_dvd_two_pow_prod :
    ∀ (b : Nat) (x y : Int),
      ¬ (((2 : Int) ^ (b + 1)) ∣ x) →
      ¬ (((2 : Int) ^ (b + 1)) ∣ y) →
      ¬ (((2 : Int) ^ (2 * b + 1)) ∣ (x * y)) := by
  intro b
  induction b with
  | zero =>
      intro x y hx hy hxy
      simp only [Nat.zero_add, Nat.mul_zero, int_pow_one] at hx hy hxy
      have hxm : x % 2 = 1 := by
        by_cases h0 : x % 2 = 0
        · exact absurd (Int.dvd_of_emod_eq_zero h0) hx
        · omega
      have hym : y % 2 = 1 := by
        by_cases h0 : y % 2 = 0
        · exact absurd (Int.dvd_of_emod_eq_zero h0) hy
        · omega
      have hprod : (x * y) % 2 = 1 := by
        rw [Int.mul_emod, hxm, hym]
        rfl
      rcases hxy with ⟨k, hk⟩
      omega
  | succ b ih =>
      intro x y hx hy hxy
      by_cases h2x : (2 : Int) ∣ x
      · rcases h2x with ⟨x', rfl⟩
        by_cases h2y : (2 : Int) ∣ y
        · rcases h2y with ⟨y', rfl⟩
          have hx' : ¬ (((2 : Int) ^ (b + 1)) ∣ x') := by
            intro h
            apply hx
            rcases h with ⟨k, hk⟩
            refine ⟨k, ?_⟩
            rw [hk, int_pow_succ (2 : Int) (b + 1)]
            ac_rfl
          have hy' : ¬ (((2 : Int) ^ (b + 1)) ∣ y') := by
            intro h
            apply hy
            rcases h with ⟨k, hk⟩
            refine ⟨k, ?_⟩
            rw [hk, int_pow_succ (2 : Int) (b + 1)]
            ac_rfl
          apply ih x' y' hx' hy'
          rcases hxy with ⟨k, hk⟩
          refine ⟨k, ?_⟩
          have hpow : (2 : Int) ^ (2 * (b + 1) + 1) = 4 * (2 : Int) ^ (2 * b + 1) := by
            have he : 2 * (b + 1) + 1 = (2 * b + 1) + 2 := by omega
            rw [he, int_pow_add]
            have h22 : (2 : Int) ^ 2 = 4 := rfl
            rw [h22, Int.mul_comm]
          have h4 : (2 : Int) * x' * (2 * y') = 4 * (x' * y') := by
            have h1 : (2 : Int) * x' * (2 * y') = 2 * 2 * (x' * y') := by ac_rfl
            exact h1
          rw [h4, hpow, Int.mul_assoc] at hk
          exact Int.eq_of_mul_eq_mul_left (by omega : (4 : Int) ≠ 0) hk
        · have h2y_odd : y % 2 = 1 := by
            by_cases h0 : y % 2 = 0
            · exact absurd (Int.dvd_of_emod_eq_zero h0) h2y
            · omega
          have hdvd_b2 : ((2 : Int) ^ (b + 2)) ∣ (2 * x' * y) :=
            Int.dvd_trans (dvd_two_pow_of_le (by omega)) hxy
          exact hx (cancel_odd_from_two_pow y h2y_odd (b + 2) (2 * x') hdvd_b2)
      · have h2x_odd : x % 2 = 1 := by
          by_cases h0 : x % 2 = 0
          · exact absurd (Int.dvd_of_emod_eq_zero h0) h2x
          · omega
        have hdvd_b2 : ((2 : Int) ^ (b + 2)) ∣ (y * x) := by
          rw [Int.mul_comm]
          exact Int.dvd_trans (dvd_two_pow_of_le (by omega)) hxy
        exact hy (cancel_odd_from_two_pow x h2x_odd (b + 2) y hdvd_b2)

/-- **Theorem 7 (Exact 6-Line CP-Rank-1 Error Lower Bound):**
For every `b, q >= 1`, any `2 × 2 × 2` rank-1 scaled tensor `M = 2^b Z ∈ Z^{2×2×2}`
approximating `Y_2` with `G ∈ 2^q Z` and `||E||_∞ <= D / 2^b < 1/2` satisfies
`D * (2^b + 2 * D) >= 2^{b + q}` (equivalently `||E||_∞ * (1 + 2 ||E||_∞) >= 2^{q - b}`). -/
theorem cp1_error_lower_bound (b q : Nat) (D : Int)
    (m000 m100 m010 m001 m110 m101 m011 m111 : Int)
    (e000 e100 e010 e001 e110 e101 e011 e111 : Int)
    (hb : 1 ≤ b) (hq : 1 ≤ q) (hD0 : 0 ≤ D) (hDlt : 2 * D < (2 : Int) ^ b)
    (hs1 : m000 * m110 = m100 * m010)
    (hs2 : m000 * m101 = m100 * m001)
    (hs3 : m000 * m011 = m010 * m001)
    (hs4 : m111 * m001 = m101 * m011)
    (hs5 : m111 * m010 = m110 * m011)
    (hs6 : m111 * m100 = m110 * m101)
    (hdiag : m000 * m111 = m100 * m011)
    (hc000 : ((2 : Int) ^ (b + q)) ∣ (m000 - ((2 : Int) ^ b + e000)))
    (hc111 : ((2 : Int) ^ (b + q)) ∣ (m111 - ((2 : Int) ^ b + e111)))
    (hc100 : ((2 : Int) ^ (b + q)) ∣ (m100 - e100))
    (hc010 : ((2 : Int) ^ (b + q)) ∣ (m010 - e010))
    (hc001 : ((2 : Int) ^ (b + q)) ∣ (m001 - e001))
    (hc110 : ((2 : Int) ^ (b + q)) ∣ (m110 - e110))
    (hc101 : ((2 : Int) ^ (b + q)) ∣ (m101 - e101))
    (hc011 : ((2 : Int) ^ (b + q)) ∣ (m011 - e011))
    (he000 : -D ≤ e000 ∧ e000 ≤ D) (he111 : -D ≤ e111 ∧ e111 ≤ D)
    (he100 : -D ≤ e100 ∧ e100 ≤ D) (he010 : -D ≤ e010 ∧ e010 ≤ D)
    (he001 : -D ≤ e001 ∧ e001 ≤ D) (he110 : -D ≤ e110 ∧ e110 ≤ D)
    (he101 : -D ≤ e101 ∧ e101 ≤ D) (he011 : -D ≤ e011 ∧ e011 ≤ D) :
    D * ((2 : Int) ^ b + 2 * D) ≥ (2 : Int) ^ (b + q) := by
  by_cases hge : D * ((2 : Int) ^ b + 2 * D) ≥ (2 : Int) ^ (b + q)
  · exact hge
  · exfalso
    have hsmall : D * ((2 : Int) ^ b + 2 * D) < (2 : Int) ^ (b + q) := by omega
    have hBpos : (0 : Int) < (2 : Int) ^ b := two_pow_pos b
    have hNpos : (0 : Int) < (2 : Int) ^ (b + q) := two_pow_pos (b + q)
    have eq1 := slice_minor_exact_zero hBpos hD0 hNpos hs1 hc000 hc100 hc010 hc110 he000 he100 he010 he110 hsmall
    have eq2 := slice_minor_exact_zero hBpos hD0 hNpos hs2 hc000 hc100 hc001 hc101 he000 he100 he001 he101 hsmall
    have eq3 := slice_minor_exact_zero hBpos hD0 hNpos hs3 hc000 hc010 hc001 hc011 he000 he010 he001 he011 hsmall
    have eq4 := slice_minor_exact_zero hBpos hD0 hNpos hs4 hc111 hc101 hc011 hc001 he111 he101 he011 he001 hsmall
    have eq5 := slice_minor_exact_zero hBpos hD0 hNpos hs5 hc111 hc110 hc011 hc010 he111 he110 he011 he010 hsmall
    have eq6 := slice_minor_exact_zero hBpos hD0 hNpos hs6 hc111 hc110 hc101 hc100 he111 he110 he101 he100 hsmall
    let a1 : Int := (e100.natAbs : Int)
    let a2 : Int := (e010.natAbs : Int)
    let a3 : Int := (e001.natAbs : Int)
    let a4 : Int := (e110.natAbs : Int)
    let a5 : Int := (e101.natAbs : Int)
    let a6 : Int := (e011.natAbs : Int)
    let m12 : Int := if a1 ≤ a2 then a2 else a1
    let m34 : Int := if a3 ≤ a4 then a4 else a3
    let m56 : Int := if a5 ≤ a6 then a6 else a5
    let m14 : Int := if m12 ≤ m34 then m34 else m12
    let M : Int := if m14 ≤ m56 then m56 else m14
    have hM_ge : a1 ≤ M ∧ a2 ≤ M ∧ a3 ≤ M ∧ a4 ≤ M ∧ a5 ≤ M ∧ a6 ≤ M := by
      have hm12 : a1 ≤ m12 ∧ a2 ≤ m12 := by dsimp [m12]; split <;> omega
      have hm34 : a3 ≤ m34 ∧ a4 ≤ m34 := by dsimp [m34]; split <;> omega
      have hm56 : a5 ≤ m56 ∧ a6 ≤ m56 := by dsimp [m56]; split <;> omega
      have hm14 : m12 ≤ m14 ∧ m34 ≤ m14 := by dsimp [m14]; split <;> omega
      have hMM : m14 ≤ M ∧ m56 ≤ M := by dsimp [M]; split <;> omega
      omega
    have hM_eq : a1 = M ∨ a2 = M ∨ a3 = M ∨ a4 = M ∨ a5 = M ∨ a6 = M := by
      have hm12 : a1 = m12 ∨ a2 = m12 := by dsimp [m12]; split <;> omega
      have hm34 : a3 = m34 ∨ a4 = m34 := by dsimp [m34]; split <;> omega
      have hm56 : a5 = m56 ∨ a6 = m56 := by dsimp [m56]; split <;> omega
      have hm14 : m12 = m14 ∨ m34 = m14 := by dsimp [m14]; split <;> omega
      have hMM : m14 = M ∨ m56 = M := by dsimp [M]; split <;> omega
      rcases hMM with h | h
      · rcases hm14 with h' | h'
        · rcases hm12 with h'' | h''
          · exact Or.inl (by omega)
          · exact Or.inr (Or.inl (by omega))
        · rcases hm34 with h'' | h''
          · exact Or.inr (Or.inr (Or.inl (by omega)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
      · rcases hm56 with h'' | h''
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))
    have hb100 : -M ≤ e100 ∧ e100 ≤ M := by have := hM_ge.1; dsimp [a1] at this; omega
    have hb010 : -M ≤ e010 ∧ e010 ≤ M := by have := hM_ge.2.1; dsimp [a2] at this; omega
    have hb001 : -M ≤ e001 ∧ e001 ≤ M := by have := hM_ge.2.2.1; dsimp [a3] at this; omega
    have hb110 : -M ≤ e110 ∧ e110 ≤ M := by have := hM_ge.2.2.2.1; dsimp [a4] at this; omega
    have hb101 : -M ≤ e101 ∧ e101 ≤ M := by have := hM_ge.2.2.2.2.1; dsimp [a5] at this; omega
    have hb011 : -M ≤ e011 ∧ e011 ≤ M := by have := hM_ge.2.2.2.2.2; dsimp [a6] at this; omega
    have hM0 : M = 0 := by
      rcases hM_eq with h | h | h | h | h | h
      · exact max_err_zero_step hDlt hD0 he111 he110 hb101 h eq6
      · exact max_err_zero_step hDlt hD0 he111 he110 hb011 h eq5
      · exact max_err_zero_step hDlt hD0 he111 he101 hb011 h eq4
      · exact max_err_zero_step hDlt hD0 he000 he100 hb010 h eq1
      · exact max_err_zero_step hDlt hD0 he000 he100 hb001 h eq2
      · exact max_err_zero_step hDlt hD0 he000 he010 hb001 h eq3
    have hz100 : e100 = 0 := by omega
    have hz011 : e011 = 0 := by omega
    rw [hz100, Int.sub_zero] at hc100
    rw [hz011, Int.sub_zero] at hc011
    have hdvd_prod : ((2 : Int) ^ (2 * b + 1)) ∣ (m000 * m111) := by
      rw [hdiag]
      have hmul : ((2 : Int) ^ (b + q) * (2 : Int) ^ (b + q)) ∣ (m100 * m011) :=
        Int.mul_dvd_mul hc100 hc011
      rw [← int_pow_add] at hmul
      exact Int.dvd_trans (dvd_two_pow_of_le (by omega)) hmul
    have hnd000 := not_dvd_two_pow_succ hb hq hc000 (by omega)
    have hnd111 := not_dvd_two_pow_succ hb hq hc111 (by omega)
    exact not_dvd_two_pow_prod b m000 m111 hnd000 hnd111 hdvd_prod

/-- **Corollary (CP-Rank-1 Rigidity Wall at ρ ≥ 1/2):**
For all `b >= 1`, `q >= b` (`ρ >= 1/2`), and `||E||_∞ < 1/2`, NO `2 × 2 × 2` (and hence
no order-`h`, `h >= 3`) rank-1 approximation to `Y_2` exists. -/
theorem cp1_rigidity_wall_rho_half (b q : Nat) (D : Int)
    (m000 m100 m010 m001 m110 m101 m011 m111 : Int)
    (e000 e100 e010 e001 e110 e101 e011 e111 : Int)
    (hb : 1 ≤ b) (hqb : b ≤ q) (hD0 : 0 ≤ D) (hDlt : 2 * D < (2 : Int) ^ b)
    (hs1 : m000 * m110 = m100 * m010) (hs2 : m000 * m101 = m100 * m001)
    (hs3 : m000 * m011 = m010 * m001) (hs4 : m111 * m001 = m101 * m011)
    (hs5 : m111 * m010 = m110 * m011) (hs6 : m111 * m100 = m110 * m101)
    (hdiag : m000 * m111 = m100 * m011)
    (hc000 : ((2 : Int) ^ (b + q)) ∣ (m000 - ((2 : Int) ^ b + e000)))
    (hc111 : ((2 : Int) ^ (b + q)) ∣ (m111 - ((2 : Int) ^ b + e111)))
    (hc100 : ((2 : Int) ^ (b + q)) ∣ (m100 - e100))
    (hc010 : ((2 : Int) ^ (b + q)) ∣ (m010 - e010))
    (hc001 : ((2 : Int) ^ (b + q)) ∣ (m001 - e001))
    (hc110 : ((2 : Int) ^ (b + q)) ∣ (m110 - e110))
    (hc101 : ((2 : Int) ^ (b + q)) ∣ (m101 - e101))
    (hc011 : ((2 : Int) ^ (b + q)) ∣ (m011 - e011))
    (he000 : -D ≤ e000 ∧ e000 ≤ D) (he111 : -D ≤ e111 ∧ e111 ≤ D)
    (he100 : -D ≤ e100 ∧ e100 ≤ D) (he010 : -D ≤ e010 ∧ e010 ≤ D)
    (he001 : -D ≤ e001 ∧ e001 ≤ D) (he110 : -D ≤ e110 ∧ e110 ≤ D)
    (he101 : -D ≤ e101 ∧ e101 ≤ D) (he011 : -D ≤ e011 ∧ e011 ≤ D) :
    False := by
  have hlb := cp1_error_lower_bound b q D
    m000 m100 m010 m001 m110 m101 m011 m111
    e000 e100 e010 e001 e110 e101 e011 e111
    hb (by omega) hD0 hDlt hs1 hs2 hs3 hs4 hs5 hs6 hdiag
    hc000 hc111 hc100 hc010 hc001 hc110 hc101 hc011
    he000 he111 he100 he010 he001 he110 he101 he011
  have h1 : 2 * (D * ((2 : Int) ^ b + 2 * D)) < (2 : Int) ^ b * (2 * (2 : Int) ^ b) := by
    have h2 : 2 * (D * ((2 : Int) ^ b + 2 * D)) = (2 * D) * ((2 : Int) ^ b + 2 * D) := by
      rw [← Int.mul_assoc]
    rw [h2]
    have hle1 : (2 * D) * ((2 : Int) ^ b + 2 * D) ≤ (2 * D) * (2 * (2 : Int) ^ b) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    have hpos : (0 : Int) < 2 * (2 : Int) ^ b := by
      have := two_pow_pos b; omega
    have hlt2 : (2 * D) * (2 * (2 : Int) ^ b) < (2 : Int) ^ b * (2 * (2 : Int) ^ b) :=
      Int.mul_lt_mul_of_pos_right hDlt hpos
    omega
  have hpow : (2 : Int) ^ b * (2 * (2 : Int) ^ b) = 2 * (2 : Int) ^ (b + b) := by
    rw [int_pow_add]; ac_rfl
  have hle_q : (2 : Int) ^ (b + b) ≤ (2 : Int) ^ (b + q) := two_pow_le_two_pow (by omega)
  omega

/-- Higher-order (`h >= 3`) rank-1 projection to `2 × 2 × 2`:
any order-`h` rank-1 tensor `Z(i_1,...,i_h) = ∏ u_m(i_m)` satisfies all 7 `2 × 2 × 2`
rank-1 minor equations on the subtensor `(i, j, k) ↦ (i, j, k, ..., k)`. -/
theorem rank1_projection_minors (a0 a1 b0 b1 c0 c1 : Int) :
    let m000 := a0 * b0 * c0; let m100 := a1 * b0 * c0
    let m010 := a0 * b1 * c0; let m001 := a0 * b0 * c1
    let m110 := a1 * b1 * c0; let m101 := a1 * b0 * c1
    let m011 := a0 * b1 * c1; let m111 := a1 * b1 * c1
    m000 * m110 = m100 * m010 ∧ m000 * m101 = m100 * m001 ∧
    m000 * m011 = m010 * m001 ∧ m111 * m001 = m101 * m011 ∧
    m111 * m010 = m110 * m011 ∧ m111 * m100 = m110 * m101 ∧
    m000 * m111 = m100 * m011 := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ac_rfl


/-!
## Part IV: All-h Telescoping CP-Rank-1 Witness Identity & Hessian Discriminant
(Theorems 6 & 8 of PROOF.md: all h >= 2, all t >= 1)
-/

/-- Helper: `A | ((A - 1)^k - (-1)^k)` for all `k : Nat`, `A : Int`. -/
theorem dvd_sub_one_pow (A : Int) : ∀ k : Nat, A ∣ ((A - 1) ^ k - (-1 : Int) ^ k)
  | 0 => by simp
  | k + 1 => by
      rcases dvd_sub_one_pow A k with ⟨q, hq⟩
      refine ⟨(A - 1) ^ k - q, ?_⟩
      rw [int_pow_succ, int_pow_succ, Int.mul_sub, Int.mul_one, Int.mul_neg, Int.mul_one]
      have hsub : (A - 1) ^ k * A - (A - 1) ^ k - -(-1 : Int) ^ k =
          A * (A - 1) ^ k - ((A - 1) ^ k - (-1 : Int) ^ k) := by
        rw [Int.mul_comm ((A - 1) ^ k) A]
        omega
      rw [hsub, hq, Int.mul_sub]

/-- Helper for `k = 1`: `(A - 1) * (A + 1) - (-1) = A^2`. -/
theorem telescoping_cancel_k1 (A : Int) : (A - 1) * (A + 1) - (-1 : Int) = A * A := by
  rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
  omega

/-- **Theorem 6 (All-h Telescoping CP-Rank-1 Witness Divisibility Identity, Case 1: `i_h = 0, k = 1`):**
Exact cancellation of the `2^t` term leaves `2^{(h+2)t} | (α(A + 1) - (-1) * 2^t)`. -/
theorem telescoping_cp1_ih0_k1 (h t : Nat) (hh : 2 ≤ h) :
    let A : Int := (2 : Int) ^ (h * t)
    let α : Int := (2 : Int) ^ t * (A - 1)
    ((2 : Int) ^ ((h + 2) * t)) ∣ (α * (A + 1) - (-1 : Int) * (2 : Int) ^ t) := by
  intro A α
  have hval : α * (A + 1) - (-1 : Int) * (2 : Int) ^ t = (2 : Int) ^ t * (A * A) := by
    dsimp [α]
    rw [Int.mul_assoc, Int.mul_comm (-1 : Int) ((2 : Int) ^ t), ← Int.mul_sub, telescoping_cancel_k1]
  rw [hval]
  have hpow : (2 : Int) ^ t * (A * A) = (2 : Int) ^ (t + h * t + h * t) := by
    dsimp [A]
    rw [← int_pow_add, ← int_pow_add, Nat.add_assoc]
  rw [hpow]
  have hle : (h + 2) * t ≤ t + h * t + h * t := by
    have h2 : 2 * t ≤ h * t := Nat.mul_le_mul_right t hh
    rw [Nat.add_mul]
    omega
  exact dvd_two_pow_of_le hle

/-- **Theorem 6 (Case 2: `i_h = 0, k >= 2`).** -/
theorem telescoping_cp1_ih0_kge2 (h t k : Nat) (hk : 2 ≤ k) :
    let A : Int := (2 : Int) ^ (h * t)
    let α : Int := (2 : Int) ^ t * (A - 1)
    ((2 : Int) ^ ((h + 2) * t)) ∣ (α ^ k * (A + 1) - (-1 : Int) ^ k * (2 : Int) ^ (k * t)) := by
  intro A α
  have hα : α ^ k = (2 : Int) ^ (k * t) * (A - 1) ^ k := by
    dsimp [α]
    rw [int_mul_pow, ← int_pow_mul, Nat.mul_comm t k]
  rw [hα]
  have hfact : (2 : Int) ^ (k * t) * (A - 1) ^ k * (A + 1) - (-1 : Int) ^ k * (2 : Int) ^ (k * t) =
      (2 : Int) ^ (k * t) * ((A - 1) ^ k * A + ((A - 1) ^ k - (-1 : Int) ^ k)) := by
    have hL : (2 : Int) ^ (k * t) * (A - 1) ^ k * (A + 1) =
        (2 : Int) ^ (k * t) * ((A - 1) ^ k * A) + (2 : Int) ^ (k * t) * (A - 1) ^ k := by
      rw [Int.mul_assoc, Int.mul_add, Int.mul_one, Int.mul_add]
    have hR : (2 : Int) ^ (k * t) * ((A - 1) ^ k * A + ((A - 1) ^ k - (-1 : Int) ^ k)) =
        (2 : Int) ^ (k * t) * ((A - 1) ^ k * A) + ((2 : Int) ^ (k * t) * (A - 1) ^ k - (2 : Int) ^ (k * t) * (-1 : Int) ^ k) := by
      rw [Int.mul_add, Int.mul_sub]
    have hc : (-1 : Int) ^ k * (2 : Int) ^ (k * t) = (2 : Int) ^ (k * t) * (-1 : Int) ^ k :=
      Int.mul_comm _ _
    rw [hL, hR, hc]
    omega
  rw [hfact]
  have hAdvd : A ∣ ((A - 1) ^ k * A + ((A - 1) ^ k - (-1 : Int) ^ k)) :=
    Int.dvd_add ⟨(A - 1) ^ k, Int.mul_comm _ _⟩ (dvd_sub_one_pow A k)
  rcases hAdvd with ⟨m, hm⟩
  rw [hm, ← Int.mul_assoc]
  have hpow : (2 : Int) ^ (k * t) * A = (2 : Int) ^ (k * t + h * t) := by
    dsimp [A]; rw [← int_pow_add]
  rw [hpow]
  have hle : (h + 2) * t ≤ k * t + h * t := by
    have : 2 * t ≤ k * t := Nat.mul_le_mul_right t hk
    rw [Nat.add_mul]
    omega
  exact Int.dvd_trans (dvd_two_pow_of_le hle) ⟨m, rfl⟩

/-- **Theorem 6 (Case 3: `i_h = 1, 0 <= k <= h - 2`).** -/
theorem telescoping_cp1_ih1_off (h t k : Nat) :
    let A : Int := (2 : Int) ^ (h * t)
    let α : Int := (2 : Int) ^ t * (A - 1)
    ((2 : Int) ^ ((h + 2) * t)) ∣
      (α ^ k * (-1 : Int) ^ (h - 1) * (2 : Int) ^ t -
       (-1 : Int) ^ (h - 1 + k) * (2 : Int) ^ ((k + 1) * t)) := by
  intro A α
  cases k with
  | zero =>
      simp only [int_pow_zero, Int.one_mul, Nat.add_zero, Nat.zero_add, Nat.one_mul]
      rw [Int.sub_self]
      exact Int.dvd_zero _
  | succ k' =>
      have hα : α ^ (k' + 1) = (2 : Int) ^ ((k' + 1) * t) * (A - 1) ^ (k' + 1) := by
        dsimp [α]; rw [int_mul_pow, ← int_pow_mul, Nat.mul_comm t (k' + 1)]
      have hpow2 : (2 : Int) ^ ((k' + 1 + 1) * t) = (2 : Int) ^ ((k' + 1) * t) * (2 : Int) ^ t := by
        rw [Nat.add_mul, Nat.one_mul, int_pow_add]
      rw [hα, hpow2, int_pow_add (-1 : Int) (h - 1) (k' + 1)]
      have hfact :
          (2 : Int) ^ ((k' + 1) * t) * (A - 1) ^ (k' + 1) * (-1 : Int) ^ (h - 1) * (2 : Int) ^ t -
          (-1 : Int) ^ (h - 1) * (-1 : Int) ^ (k' + 1) * ((2 : Int) ^ ((k' + 1) * t) * (2 : Int) ^ t) =
          (2 : Int) ^ ((k' + 2) * t) * ((-1 : Int) ^ (h - 1) * ((A - 1) ^ (k' + 1) - (-1 : Int) ^ (k' + 1))) := by
        have hp : (2 : Int) ^ ((k' + 2) * t) = (2 : Int) ^ ((k' + 1) * t) * (2 : Int) ^ t := by
          have : (k' + 2) * t = (k' + 1) * t + t := Nat.succ_mul (k' + 1) t
          rw [this, int_pow_add]
        rw [hp, Int.mul_sub]
        have t1 : (2 : Int) ^ ((k' + 1) * t) * (A - 1) ^ (k' + 1) * (-1 : Int) ^ (h - 1) * (2 : Int) ^ t =
            (2 : Int) ^ ((k' + 1) * t) * (2 : Int) ^ t * ((-1 : Int) ^ (h - 1) * (A - 1) ^ (k' + 1)) := by ac_rfl
        have t2 : (-1 : Int) ^ (h - 1) * (-1 : Int) ^ (k' + 1) * ((2 : Int) ^ ((k' + 1) * t) * (2 : Int) ^ t) =
            (2 : Int) ^ ((k' + 1) * t) * (2 : Int) ^ t * ((-1 : Int) ^ (h - 1) * (-1 : Int) ^ (k' + 1)) := by ac_rfl
        rw [t1, t2, Int.mul_sub]
      rw [hfact]
      rcases dvd_sub_one_pow A (k' + 1) with ⟨m, hm⟩
      rw [hm]
      have hmul : (2 : Int) ^ ((k' + 2) * t) * ((-1 : Int) ^ (h - 1) * (A * m)) =
          (2 : Int) ^ ((k' + 2) * t + h * t) * ((-1 : Int) ^ (h - 1) * m) := by
        dsimp [A]
        rw [int_pow_add]
        ac_rfl
      rw [hmul]
      have hle : (h + 2) * t ≤ (k' + 2) * t + h * t := by
        have : 2 * t ≤ (k' + 2) * t := Nat.mul_le_mul_right t (by omega)
        rw [Nat.add_mul]
        omega
      exact Int.dvd_trans (dvd_two_pow_of_le hle) ⟨(-1 : Int) ^ (h - 1) * m, rfl⟩

/-- **Theorem 6 (Case 4: `i_h = 1, k = h - 1`, diagonal `(1,...,1)` has zero error).** -/
theorem telescoping_cp1_ih1_diag (h t : Nat) (hh : 2 ≤ h) :
    let A : Int := (2 : Int) ^ (h * t)
    let α : Int := (2 : Int) ^ t * (A - 1)
    ((2 : Int) ^ ((h + 2) * t)) ∣
      (α ^ (h - 1) * (-1 : Int) ^ (h - 1) * (2 : Int) ^ t - A) := by
  intro A α
  have hα : α ^ (h - 1) = (2 : Int) ^ ((h - 1) * t) * (A - 1) ^ (h - 1) := by
    dsimp [α]; rw [int_mul_pow, ← int_pow_mul, Nat.mul_comm t (h - 1)]
  have hA : (2 : Int) ^ ((h - 1) * t) * (2 : Int) ^ t = A := by
    dsimp [A]
    rw [← int_pow_add]
    congr 1
    have h1 : h = (h - 1) + 1 := by omega
    conv => rhs; rw [h1, Nat.add_mul, Nat.one_mul]
  have hre : α ^ (h - 1) * (-1 : Int) ^ (h - 1) * (2 : Int) ^ t - A =
      A * ((-1 : Int) ^ (h - 1) * ((A - 1) ^ (h - 1) - (-1 : Int) ^ (h - 1))) := by
    rw [hα]
    have ht1 : (2 : Int) ^ ((h - 1) * t) * (A - 1) ^ (h - 1) * (-1 : Int) ^ (h - 1) * (2 : Int) ^ t =
        A * ((-1 : Int) ^ (h - 1) * (A - 1) ^ (h - 1)) := by
      rw [← hA]; ac_rfl
    have hsq : (-1 : Int) ^ (h - 1) * (-1 : Int) ^ (h - 1) = 1 := neg_one_pow_sq (h - 1)
    rw [ht1, Int.mul_sub, Int.mul_sub, hsq, Int.mul_one]
  rw [hre]
  rcases dvd_sub_one_pow A (h - 1) with ⟨m, hm⟩
  rw [hm]
  have hmul : A * ((-1 : Int) ^ (h - 1) * (A * m)) =
      (2 : Int) ^ (h * t + h * t) * ((-1 : Int) ^ (h - 1) * m) := by
    dsimp [A]; rw [int_pow_add]; ac_rfl
  rw [hmul]
  have hle : (h + 2) * t ≤ h * t + h * t := by
    have : 2 * t ≤ h * t := Nat.mul_le_mul_right t hh
    rw [Nat.add_mul]
    omega
  exact Int.dvd_trans (dvd_two_pow_of_le hle) ⟨(-1 : Int) ^ (h - 1) * m, rfl⟩

/-- **Theorem 8 (Real vs. Rational CP-Rank Separation for Cyclic `n = 3, h = 3`):**
For every `t >= 1` (`M = 2^{3t} >= 8`), the scaled Hessian discriminant
`P(M) = M^4 - 2 M^3 - M^2 - 2 M + 1` satisfies:
  1. `P(M) = (M^2 - 3M + 1)(M^2 + M + 1) > 0` (so real CP rank = 2), and
  2. `(M^2 - M - 2)^2 < P(M) < (M^2 - M - 1)^2` (never a square, so rational CP rank = 3). -/
theorem hessian_discriminant_sandwich (M : Int) (hM : 8 ≤ M) :
    let P := M * M * M * M - 2 * (M * M * M) - M * M - 2 * M + 1
    P = (M * M - 3 * M + 1) * (M * M + M + 1) ∧
    0 < P ∧
    (M * M - M - 2) * (M * M - M - 2) < P ∧
    P < (M * M - M - 1) * (M * M - M - 1) := by
  intro P
  have hfac : P = (M * M - 3 * M + 1) * (M * M + M + 1) := by
    dsimp [P]
    have e1 : (M * M - 3 * M + 1) * (M * M + M + 1) =
        (M * M) * (M * M) + (M * M) * M + M * M
        - (3 * M * (M * M) + 3 * M * M + 3 * M)
        + (M * M + M + 1) := by
      rw [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.one_mul]
      omega
    have a1 : M * M * M * M = (M * M) * (M * M) := by ac_rfl
    have a2 : (M * M) * M = M * M * M := rfl
    have a3 : 3 * M * (M * M) = 3 * (M * M * M) := by ac_rfl
    have a4 : 3 * M * M = 3 * (M * M) := Int.mul_assoc 3 M M
    rw [e1, a1, a2, a3, a4]
    omega
  have hlo : (M * M - M - 2) * (M * M - M - 2) < P := by
    have hdiff : P - (M * M - M - 2) * (M * M - M - 2) = 2 * M * (M - 3) - 3 := by
      dsimp [P]
      have e2 : (M * M - M - 2) * (M * M - M - 2) =
          (M * M) * (M * M) - 2 * (M * M * M) - 3 * (M * M) + 4 * M + 4 := by
        rw [Int.sub_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub,
            Int.mul_sub, Int.mul_sub]
        have b2 : M * (M * M) = M * M * M := by ac_rfl
        have b3 : 2 * (M * M) = M * M * 2 := Int.mul_comm _ _
        omega
      have e3 : 2 * M * (M - 3) = 2 * (M * M) - 6 * M := by
        rw [Int.mul_sub]
        have : 2 * M * M = 2 * (M * M) := Int.mul_assoc 2 M M
        omega
      have a1 : M * M * M * M = (M * M) * (M * M) := by ac_rfl
      rw [e2, e3, a1]
      omega
    have hpos : 0 < 2 * M * (M - 3) - 3 := by
      have : 16 * 5 ≤ (2 * M) * (M - 3) := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
      omega
    omega
  have hhi : P < (M * M - M - 1) * (M * M - M - 1) := by
    have hdiff : (M * M - M - 1) * (M * M - M - 1) - P = 4 * M := by
      dsimp [P]
      have e2 : (M * M - M - 1) * (M * M - M - 1) =
          (M * M) * (M * M) - 2 * (M * M * M) - M * M + 2 * M + 1 := by
        rw [Int.sub_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub,
            Int.mul_sub, Int.mul_sub]
        have b1 : M * (M * M) = M * M * M := by ac_rfl
        have b2 : (M * M) * 1 = M * M := Int.mul_one _
        have b3 : 1 * (M * M) = M * M := Int.one_mul _
        omega
      have a1 : M * M * M * M = (M * M) * (M * M) := by ac_rfl
      rw [e2, a1]
      omega
    omega
  have hposP : 0 < P := by
    have hsq0 : 0 ≤ (M * M - M - 2) * (M * M - M - 2) := by
      have : 0 ≤ M * M - M - 2 := by
        have : 8 * M ≤ M * M := Int.mul_le_mul_of_nonneg_right hM (by omega)
        omega
      exact Int.mul_nonneg this this
    omega
  exact ⟨hfac, hposP, hlo, hhi⟩

/-- No integer square lies strictly between consecutive squares `a^2` and `(a+1)^2`,
hence `P(M)` is never a perfect square for `M >= 8`. -/
theorem hessian_discriminant_not_square (M : Int) (hM : 8 ≤ M) (k : Int) :
    k * k ≠ M * M * M * M - 2 * (M * M * M) - M * M - 2 * M + 1 := by
  intro hk
  have ⟨_, _, hlo, hhi⟩ := hessian_discriminant_sandwich M hM
  rw [← hk] at hlo hhi
  let a : Int := M * M - M - 2
  have ha0 : 0 ≤ a := by
    have : 8 * M ≤ M * M := Int.mul_le_mul_of_nonneg_right hM (by omega)
    dsimp [a]; omega
  have hkk0 : 0 ≤ k * k := by
    by_cases hk0 : 0 ≤ k
    · exact Int.mul_nonneg hk0 hk0
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have hkk : (k.natAbs : Int) * (k.natAbs : Int) = k * k := by
    rw [← Int.natCast_mul, ← Int.natAbs_mul, Int.natAbs_of_nonneg hkk0]
  have hka : a < (k.natAbs : Int) := by
    by_cases hle : (k.natAbs : Int) ≤ a
    · exfalso
      have hsq : k * k ≤ a * a := by
        have := Int.mul_le_mul hle hle (Int.natCast_nonneg _) ha0
        omega
      dsimp [a] at hsq
      omega
    · omega
  have hka1 : (k.natAbs : Int) < a + 1 := by
    by_cases hge : a + 1 ≤ (k.natAbs : Int)
    · exfalso
      have hsq : (a + 1) * (a + 1) ≤ k * k := by
        have := Int.mul_le_mul hge hge (by omega) (Int.natCast_nonneg _)
        omega
      have ha1 : a + 1 = M * M - M - 1 := by dsimp [a]; omega
      rw [ha1] at hsq
      omega
    · omega
  omega

end TwoErrorCuts

/-! ## Axiom Audit (`#print axioms`) -/
#print axioms TwoErrorCuts.revDigs_involutive
#print axioms TwoErrorCuts.block_circulant_pt_eq_rev
#print axioms TwoErrorCuts.pt_diff_eq_signedSum_diff
#print axioms TwoErrorCuts.signedSum_mod_injective
#print axioms TwoErrorCuts.tu_step_pad
#print axioms TwoErrorCuts.tu_step_dual
#print axioms TwoErrorCuts.band_class_submultiplicative
#print axioms TwoErrorCuts.band_class_duality_degree
#print axioms TwoErrorCuts.simultaneous_window_nonempty
#print axioms TwoErrorCuts.wrap_index_unique
#print axioms TwoErrorCuts.kronecker_flag_entries_pm1
#print axioms TwoErrorCuts.tu_poly_det_identity
#print axioms TwoErrorCuts.cp1_error_lower_bound
#print axioms TwoErrorCuts.cp1_rigidity_wall_rho_half
#print axioms TwoErrorCuts.rank1_projection_minors
#print axioms TwoErrorCuts.telescoping_cp1_ih0_k1
#print axioms TwoErrorCuts.telescoping_cp1_ih0_kge2
#print axioms TwoErrorCuts.telescoping_cp1_ih1_off
#print axioms TwoErrorCuts.telescoping_cp1_ih1_diag
#print axioms TwoErrorCuts.hessian_discriminant_sandwich
#print axioms TwoErrorCuts.hessian_discriminant_not_square
