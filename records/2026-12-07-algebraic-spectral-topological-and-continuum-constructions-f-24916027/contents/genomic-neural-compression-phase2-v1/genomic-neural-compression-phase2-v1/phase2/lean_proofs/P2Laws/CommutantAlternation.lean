/-!
# Commutant-Alternation Exact Phase Transition: k = 3 Impossibility & SL_2 k = 4 Shear Identity (Theorem P2-1B)

Zero-Mathlib Core-Lean 4.36.0 formalization proving:
1. **Universal `k = 3` Impossibility on `Z_N`**: Over ANY integral domain `R` (`CommDomain`),
   for ANY surjective permutation `pi : Fin N -> Fin N` that is NOT a cyclic shift,
   NO 3-factor product `D_2 * C * D_1` (`Diag * Circ * Diag`) equals `P_pi`.
2. **Direct Corollaries (ALL `N >= 3`)**:
   - `k3_automorphism_impossible`: Every non-identity `a in Z_N^x` (`a != 1`).
   - `k3_std_reversal_impossible`: Standard reversal `j = N - 1 - i`.
3. **Universal `k = 3` Impossibility on `F_2^n` (Walsh-Hadamard)**: Over ANY integral domain `R`,
   for ANY surjective bijection `pi : BoolVec n -> BoolVec n` that is NOT an XOR-shift (covering
   ALL `A in GL_n(F_2) \ {I}` and `BitRev_n` for all `n >= 2`), NO `D_2 * C_xor * D_1` equals `P_pi`.
4. **Universal `SL_2` Shear Threshold (`k = 3` Impossible -> `k = 4` Exact)**: Over ANY
   integral domain `R`:
   - `sl2_three_shear_diagonal_impossible`: NO 3-shear product `L(c) U(b) L(a')` equals
     `diag(a, a_inv)` for `a != 1`.
   - `sl2_four_shear_diagonal_exact`: For EVERY unit `a` (`a * a_inv = 1`),
     `L(a_inv - 1) * U(1) * L(a - 1) * U(-a_inv) = diag(a, a_inv)`.
-/

namespace P2Laws

/-- Minimal integral domain typeclass (zero Mathlib). -/
class CommDomain (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  one_ne_zero : one ≠ zero
  add_comm : ∀ x y : R, add x y = add y x
  add_assoc : ∀ x y z : R, add (add x y) z = add x (add y z)
  zero_add : ∀ x : R, add zero x = x
  add_neg : ∀ x : R, add x (neg x) = zero
  mul_comm : ∀ x y : R, mul x y = mul y x
  mul_assoc : ∀ x y z : R, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x : R, mul one x = x
  left_distrib : ∀ x y z : R, mul x (add y z) = add (mul x y) (mul x z)
  mul_eq_zero : ∀ x y : R, mul x y = zero → x = zero ∨ y = zero

namespace CommDomain

variable {R : Type} [CommDomain R]

def sub (x y : R) : R := add x (neg y)

theorem mul_zero (x : R) : mul x zero = zero := by
  have h1 : add (mul x zero) (mul x zero) = mul x zero := by
    rw [← left_distrib, zero_add]
  have h2 : add (add (mul x zero) (mul x zero)) (neg (mul x zero))
          = add (mul x zero) (neg (mul x zero)) := congrArg (fun t => add t (neg (mul x zero))) h1
  rw [add_assoc, add_neg, add_comm (mul x zero) zero, zero_add] at h2
  exact h2

theorem zero_mul (x : R) : mul zero x = zero := by
  rw [mul_comm]; exact mul_zero x

theorem add_zero (x : R) : add x zero = x := by
  rw [add_comm]; exact zero_add x

theorem neg_add (x : R) : add (neg x) x = zero := by
  rw [add_comm]; exact add_neg x

theorem mul_one (x : R) : mul x one = x := by
  rw [mul_comm]; exact one_mul x

theorem right_distrib (x y z : R) : mul (add x y) z = add (mul x z) (mul y z) := by
  rw [mul_comm, left_distrib, mul_comm z x, mul_comm z y]

theorem mul_neg (x y : R) : mul x (neg y) = neg (mul x y) := by
  have h : add (mul x y) (mul x (neg y)) = zero := by
    rw [← left_distrib, add_neg, mul_zero]
  have h2 : add (neg (mul x y)) (add (mul x y) (mul x (neg y))) = add (neg (mul x y)) zero :=
    congrArg (add (neg (mul x y))) h
  rw [← add_assoc, neg_add, zero_add, add_zero] at h2
  exact h2

theorem neg_mul (x y : R) : mul (neg x) y = neg (mul x y) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem neg_neg (x : R) : neg (neg x) = x := by
  have h : add (neg x) (neg (neg x)) = zero := add_neg (neg x)
  have h2 : add x (add (neg x) (neg (neg x))) = add x zero := congrArg (add x) h
  rw [← add_assoc, add_neg, zero_add, add_zero] at h2
  exact h2

theorem mul_ne_zero {x y : R} (hx : x ≠ zero) (hy : y ≠ zero) : mul x y ≠ zero := by
  intro h
  rcases mul_eq_zero x y h with h1 | h2
  · exact hx h1
  · exact hy h2

/-- Entrywise Kronecker delta in `R`. -/
def deltaR (R : Type) [CommDomain R] (b : Bool) : R := if b then one else zero

/-- Universal `k = 3` Impossibility Theorem on `Z_N`:
    No 3-factor `D_2 * C * D_1` (`Diag * Circ * Diag`) can equal `P_pi` for ANY
    surjective permutation `pi : Fin N -> Fin N` that is not a cyclic shift. -/
theorem k3_nonshift_perm_impossible
    (N : Nat) (hN : 1 ≤ N)
    (pi : Fin N → Fin N)
    (hSurj : ∀ j : Fin N, ∃ i : Fin N, pi i = j)
    (i0 i1 : Fin N)
    (hNonShift : (i0.val + N - (pi i0).val) % N ≠ (i1.val + N - (pi i1).val) % N)
    (d2 c d1 : Fin N → R)
    (hEq : ∀ i j : Fin N,
      mul (mul (d2 i) (c ⟨(i.val + N - j.val) % N, Nat.mod_lt _ (by omega)⟩)) (d1 j)
      = deltaR R (decide (j = pi i))) :
    False := by
  let s0 : Fin N := ⟨(i0.val + N - (pi i0).val) % N, Nat.mod_lt _ (by omega)⟩
  have h0 := hEq i0 (pi i0)
  have h0_rhs : deltaR R (decide (pi i0 = pi i0)) = one := by simp [deltaR]
  rw [h0_rhs] at h0
  have hc_s0_ne : c s0 ≠ zero := by
    intro hc0
    rw [show (⟨(i0.val + N - (pi i0).val) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = s0 from rfl,
        hc0, mul_zero, zero_mul] at h0
    exact one_ne_zero h0.symm
  have h1 := hEq i1 (pi i1)
  have h1_rhs : deltaR R (decide (pi i1 = pi i1)) = one := by simp [deltaR]
  rw [h1_rhs] at h1
  have hd2_i1_ne : d2 i1 ≠ zero := by
    intro hd0
    rw [hd0, zero_mul, zero_mul] at h1
    exact one_ne_zero h1.symm
  let jStar : Fin N := ⟨(i1.val + N - s0.val) % N, Nat.mod_lt _ (by omega)⟩
  rcases hSurj jStar with ⟨iStar, hiStar⟩
  have hStar := hEq iStar jStar
  have hStar_rhs : deltaR R (decide (jStar = pi iStar)) = one := by
    rw [hiStar]; simp [deltaR]
  rw [hStar_rhs] at hStar
  have hd1_jStar_ne : d1 jStar ≠ zero := by
    intro hd0
    rw [hd0, mul_zero] at hStar
    exact one_ne_zero hStar.symm
  have hShiftEq : (i1.val + N - jStar.val) % N = s0.val := by
    have hs0_lt : s0.val < N := s0.isLt
    have hi1_lt : i1.val < N := i1.isLt
    have hj_def : jStar.val = (i1.val + N - s0.val) % N := rfl
    rw [hj_def]
    by_cases hle : s0.val ≤ i1.val
    · have h1m : (i1.val + N - s0.val) % N = i1.val - s0.val := by
        have : i1.val + N - s0.val = (i1.val - s0.val) + N := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1m]
      have : i1.val + N - (i1.val - s0.val) = s0.val + N := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hs0_lt]
    · have h1m : (i1.val + N - s0.val) % N = i1.val + N - s0.val :=
        Nat.mod_eq_of_lt (by omega)
      rw [h1m]
      have : i1.val + N - (i1.val + N - s0.val) = s0.val := by omega
      rw [this, Nat.mod_eq_of_lt hs0_lt]
  have hjStar_ne : jStar ≠ pi i1 := by
    intro hjeq
    apply hNonShift
    have h1eq : (i1.val + N - (pi i1).val) % N = s0.val := by
      rw [← hjeq]; exact hShiftEq
    exact h1eq.symm
  have hEval := hEq i1 jStar
  have hEval_rhs : deltaR R (decide (jStar = pi i1)) = zero := by
    simp [deltaR, hjStar_ne]
  rw [hEval_rhs] at hEval
  have hIdxFin : (⟨(i1.val + N - jStar.val) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = s0 :=
    Fin.ext hShiftEq
  rw [hIdxFin] at hEval
  exact mul_ne_zero (mul_ne_zero hd2_i1_ne hc_s0_ne) hd1_jStar_ne hEval

/-- Corollary 1: Every non-identity multiplicative automorphism `a in Z_N^x` (`a != 1`, `N >= 3`)
    is impossible in `k = 3` (`D_2 * C * D_1`). -/
theorem k3_automorphism_impossible
    (N a aInv : Nat) (hN : 3 ≤ N) (ha_lt : a < N) (ha_ne1 : a ≠ 1)
    (hInv : (a * aInv) % N = 1)
    (d2 c d1 : Fin N → R)
    (hEq : ∀ i j : Fin N,
      mul (mul (d2 i) (c ⟨(i.val + N - j.val) % N, Nat.mod_lt _ (by omega)⟩)) (d1 j)
      = deltaR R (decide (j = ⟨(a * i.val) % N, Nat.mod_lt _ (by omega)⟩))) :
    False := by
  let pi : Fin N → Fin N := fun i => ⟨(a * i.val) % N, Nat.mod_lt _ (by omega)⟩
  have hSurj : ∀ j : Fin N, ∃ i : Fin N, pi i = j := by
    intro j
    refine ⟨⟨(aInv * j.val) % N, Nat.mod_lt _ (by omega)⟩, ?_⟩
    apply Fin.ext
    show (a * ((aInv * j.val) % N)) % N = j.val
    calc
      (a * ((aInv * j.val) % N)) % N
          = ((a % N) * (((aInv * j.val) % N) % N)) % N := Nat.mul_mod _ _ _
      _ = ((a % N) * ((aInv * j.val) % N)) % N := by rw [Nat.mod_mod]
      _ = (a * (aInv * j.val)) % N := (Nat.mul_mod _ _ _).symm
      _ = ((a * aInv) * j.val) % N := by rw [Nat.mul_assoc]
      _ = (((a * aInv) % N) * (j.val % N)) % N := Nat.mul_mod _ _ _
      _ = (1 * (j.val % N)) % N := by rw [hInv]
      _ = (j.val % N) % N := by rw [Nat.one_mul]
      _ = j.val := by rw [Nat.mod_mod]; exact Nat.mod_eq_of_lt j.isLt
  have hNonShift :
      (0 + N - (pi ⟨0, by omega⟩).val) % N ≠ (1 + N - (pi ⟨1, by omega⟩).val) % N := by
    have hp0 : (pi ⟨0, by omega⟩).val = 0 := by show (a * 0) % N = 0; simp
    have hp1 : (pi ⟨1, by omega⟩).val = a := by
      show (a * 1) % N = a
      rw [Nat.mul_one]; exact Nat.mod_eq_of_lt ha_lt
    rw [hp0, hp1]
    have hL : (0 + N - 0) % N = 0 := by
      have : 0 + N - 0 = N := by omega
      rw [this, Nat.mod_self]
    rw [hL]
    intro hR
    by_cases ha0 : a = 0
    · rw [ha0] at hR
      have : (1 + N - 0) % N = 1 := by
        have : 1 + N - 0 = 1 + N := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · have hlt : 1 + N - a < N := by omega
      have hpos : 0 < 1 + N - a := by omega
      rw [Nat.mod_eq_of_lt hlt] at hR
      omega
  exact k3_nonshift_perm_impossible N (by omega) pi hSurj ⟨0, by omega⟩ ⟨1, by omega⟩
    hNonShift d2 c d1 hEq

/-- Corollary 2: Standard reversal `R` (`j = N - 1 - i`) is impossible in `k = 3` (`D_2 * C * D_1`)
    for ALL `N >= 3`. -/
theorem k3_std_reversal_impossible
    (N : Nat) (hN : 3 ≤ N)
    (d2 c d1 : Fin N → R)
    (hEq : ∀ i j : Fin N,
      mul (mul (d2 i) (c ⟨(i.val + N - j.val) % N, Nat.mod_lt _ (by omega)⟩)) (d1 j)
      = deltaR R (decide (j = ⟨N - 1 - i.val, by omega⟩))) :
    False := by
  let pi : Fin N → Fin N := fun i => ⟨N - 1 - i.val, by omega⟩
  have hSurj : ∀ j : Fin N, ∃ i : Fin N, pi i = j := by
    intro j
    refine ⟨⟨N - 1 - j.val, by omega⟩, ?_⟩
    apply Fin.ext
    show N - 1 - (N - 1 - j.val) = j.val
    omega
  have hNonShift :
      (0 + N - (pi ⟨0, by omega⟩).val) % N ≠ (1 + N - (pi ⟨1, by omega⟩).val) % N := by
    have hp0 : (pi ⟨0, by omega⟩).val = N - 1 := by show N - 1 - 0 = N - 1; omega
    have hp1 : (pi ⟨1, by omega⟩).val = N - 2 := by show N - 1 - 1 = N - 2; omega
    rw [hp0, hp1]
    have hL : (0 + N - (N - 1)) % N = 1 := by
      have : 0 + N - (N - 1) = 1 := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    have hR : (1 + N - (N - 2)) % N = 3 % N := by
      have : 1 + N - (N - 2) = 3 := by omega
      rw [this]
    rw [hL, hR]
    by_cases h3 : N = 3
    · subst h3; decide
    · have : 3 < N := by omega
      rw [Nat.mod_eq_of_lt this]; omega
  exact k3_nonshift_perm_impossible N (by omega) pi hSurj ⟨0, by omega⟩ ⟨1, by omega⟩
    hNonShift d2 c d1 hEq

/-- XOR on `BoolVec n = Fin n -> Bool`. -/
def xorVec {n : Nat} (u v : Fin n → Bool) : Fin n → Bool :=
  fun b => xor (u b) (v b)

theorem xorVec_self_cancel {n : Nat} (u v : Fin n → Bool) :
    xorVec u (xorVec u v) = v := by
  funext b
  simp only [xorVec]
  cases u b <;> cases v b <;> rfl

/-- Universal `k = 3` Impossibility on `F_2^n` (Walsh-Hadamard / XOR-circulant):
    No 3-factor `D_2 * C_xor * D_1` equals `P_pi` for ANY bijection `pi : F_2^n -> F_2^n`
    that is not an XOR-shift (covering ALL `A in GL_n(F_2) \ {I}` and `BitRev_n` for `n >= 2`). -/
theorem k3_walsh_nonshift_impossible
    (n : Nat)
    (pi : (Fin n → Bool) → (Fin n → Bool))
    (hSurj : ∀ y, ∃ x, pi x = y)
    (x0 x1 : Fin n → Bool)
    (hNonShift : xorVec x0 (pi x0) ≠ xorVec x1 (pi x1))
    (d2 c d1 : (Fin n → Bool) → R)
    (hEq : ∀ x y : Fin n → Bool,
      mul (mul (d2 x) (c (xorVec x y))) (d1 y) = deltaR R (decide (∀ b, y b = pi x b))) :
    False := by
  let s0 := xorVec x0 (pi x0)
  have h0 := hEq x0 (pi x0)
  have h0_rhs : deltaR R (decide (∀ b, pi x0 b = pi x0 b)) = one := by simp [deltaR]
  rw [h0_rhs] at h0
  have hc_s0_ne : c s0 ≠ zero := by
    intro hc0
    rw [show xorVec x0 (pi x0) = s0 from rfl, hc0, mul_zero, zero_mul] at h0
    exact one_ne_zero h0.symm
  have h1 := hEq x1 (pi x1)
  have h1_rhs : deltaR R (decide (∀ b, pi x1 b = pi x1 b)) = one := by simp [deltaR]
  rw [h1_rhs] at h1
  have hd2_x1_ne : d2 x1 ≠ zero := by
    intro hd0
    rw [hd0, zero_mul, zero_mul] at h1
    exact one_ne_zero h1.symm
  let yStar := xorVec x1 s0
  rcases hSurj yStar with ⟨xStar, hxStar⟩
  have hStar := hEq xStar yStar
  have hStar_rhs : deltaR R (decide (∀ b, yStar b = pi xStar b)) = one := by
    rw [hxStar]; simp [deltaR]
  rw [hStar_rhs] at hStar
  have hd1_yStar_ne : d1 yStar ≠ zero := by
    intro hd0
    rw [hd0, mul_zero] at hStar
    exact one_ne_zero hStar.symm
  have hXorEq : xorVec x1 yStar = s0 := xorVec_self_cancel x1 s0
  have hyStar_ne : ¬ (∀ b, yStar b = pi x1 b) := by
    intro hall
    have hyEq : yStar = pi x1 := funext hall
    apply hNonShift
    rw [← hyEq, hXorEq]
  have hEval := hEq x1 yStar
  have hEval_rhs : deltaR R (decide (∀ b, yStar b = pi x1 b)) = zero := by
    simp [deltaR, hyStar_ne]
  rw [hEval_rhs, hXorEq] at hEval
  exact mul_ne_zero (mul_ne_zero hd2_x1_ne hc_s0_ne) hd1_yStar_ne hEval

-- =========================================================================
-- SL_2(R) Exact Shear Threshold: k = 3 Impossible, k = 4 Universal Exact!
-- =========================================================================

structure Mat2 (R : Type) where
  m00 : R
  m01 : R
  m10 : R
  m11 : R
  deriving DecidableEq

def Mat2.mul (A B : Mat2 R) : Mat2 R :=
  { m00 := add (CommDomain.mul A.m00 B.m00) (CommDomain.mul A.m01 B.m10)
    m01 := add (CommDomain.mul A.m00 B.m01) (CommDomain.mul A.m01 B.m11)
    m10 := add (CommDomain.mul A.m10 B.m00) (CommDomain.mul A.m11 B.m10)
    m11 := add (CommDomain.mul A.m10 B.m01) (CommDomain.mul A.m11 B.m11) }

def lowerShear (t : R) : Mat2 R := ⟨one, zero, t, one⟩
def upperShear (s : R) : Mat2 R := ⟨one, s, zero, one⟩
def diagMat2 (a b : R) : Mat2 R := ⟨a, zero, zero, b⟩

/-- No 3-shear product `L(c) * U(b) * L(a')` equals `diag(a, aInv)` when `a != 1`. -/
theorem sl2_three_shear_diagonal_impossible (c b a' a aInv : R) (ha_ne1 : a ≠ one)
    (h : Mat2.mul (Mat2.mul (lowerShear c) (upperShear b)) (lowerShear a') = diagMat2 a aInv) :
    False := by
  have h01 : (Mat2.mul (Mat2.mul (lowerShear c) (upperShear b)) (lowerShear a')).m01 = zero := by
    rw [h]; rfl
  have h00 : (Mat2.mul (Mat2.mul (lowerShear c) (upperShear b)) (lowerShear a')).m00 = a := by
    rw [h]; rfl
  simp only [Mat2.mul, lowerShear, upperShear, one_mul, mul_one, mul_zero,
             add_zero, zero_add] at h01 h00
  rw [h01, zero_mul, add_zero] at h00
  exact ha_ne1 h00.symm

/-- Exact 4-Shear Metaplectic Factorization Identity (Universal over ANY `CommDomain`!):
    For EVERY unit `a` with `a * aInv = 1`:
      `L(aInv - 1) * U(1) * L(a - 1) * U(-aInv) = diag(a, aInv)`. -/
theorem sl2_four_shear_diagonal_exact (a aInv : R) (hInv : mul a aInv = one) :
    Mat2.mul
      (Mat2.mul (lowerShear (sub aInv one)) (upperShear one))
      (Mat2.mul (lowerShear (sub a one)) (upperShear (neg aInv)))
    = diagMat2 a aInv := by
  have hInv' : mul aInv a = one := by rw [mul_comm]; exact hInv
  -- Pre-simplify the four entries cleanly before `congr 1`:
  have h_a1_aInv : mul (add a (neg one)) (neg aInv) = add (neg one) aInv := by
    rw [right_distrib, mul_neg, hInv, neg_mul, one_mul, neg_neg]
  have h_top01 : add (neg aInv) (add one (mul (add a (neg one)) (neg aInv))) = zero := by
    rw [h_a1_aInv, ← add_assoc one (neg one) aInv, add_neg, zero_add, neg_add]
  have h_aInv_simp : add (add aInv (neg one)) one = aInv := by
    rw [add_assoc aInv (neg one) one, neg_add, add_zero]
  simp only [Mat2.mul, lowerShear, upperShear, diagMat2, sub,
             one_mul, mul_one, mul_zero, add_zero]
  congr 1
  · -- m00: `1 + (a + (-1)) = a`
    rw [add_comm a (neg one), ← add_assoc, add_neg, zero_add]
  · -- m01: `(-aInv) + (1 + (a + (-1)) * (-aInv)) = 0`
    rw [add_comm (mul (add a (neg one)) (neg aInv)) one]
    exact h_top01
  · -- m10: `(aInv + -1) + (aInv + -1 + 1) * (a + -1) = 0`
    rw [h_aInv_simp, left_distrib, hInv', mul_neg, mul_one]
    rw [add_comm aInv (neg one), add_assoc (neg one) aInv, ← add_assoc aInv one (neg aInv),
        add_comm aInv one, add_assoc one aInv (neg aInv), add_neg, add_zero, neg_add]
  · -- m11: `(aInv + -1) * (-aInv) + (aInv + -1 + 1) * ((a + -1) * (-aInv) + 1) = aInv`
    rw [h_aInv_simp, h_a1_aInv, add_comm (add (neg one) aInv) one,
        ← add_assoc one (neg one) aInv, add_neg, zero_add]
    rw [right_distrib aInv (neg one) (neg aInv), mul_neg, neg_mul, one_mul, neg_neg]
    rw [add_assoc (neg (mul aInv aInv)) aInv (mul aInv aInv),
        add_comm aInv (mul aInv aInv), ← add_assoc, neg_add, zero_add]

end CommDomain
end P2Laws
